import PhaseTwo.KernelFieldFiber

/-! # Equal dimensions and equivalent kernel and scheme tests at every rational pair -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) {x : Null G} {y : Invol G} (hp : Pair red x y)

def FixesOnTests (x : Null G) (y : Invol G) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (v : A →ₗ[K] R),
    DerivesAt (1 : G.Point R) v → DLine.CommutesWith x.val v → G.adj (base R y.val)⁻¹ v = v

theorem fixes_tests (x : Null G) (y : Invol G) : Fixes x y ↔ FixesOnTests x y := by
  constructor
  · intro h R _ _ v hv hc
    rw [← base_inv,adj_base]
    apply LinearMap.ext
    intro a
    apply Representation.dual_ext (K := K)
    intro u
    exact congrArg (fun z : G.lie => z.val.lin a)
      (h ⟨Dual.ofLin G (u.comp v),hv.specialize u⟩ (DLine.bracket_specialize hv hc u))
  intro h v hv
  have he := h K v.val.lin v.property ((DLine.field_bracket x.val v).mpr hv)
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [localAd_lin]
  exact LinearMap.congr_fun he a

include hp
theorem dimension :
    Module.finrank K (diffOp y.val).ker = Module.finrank K (G.model.ad x.val).ker := by
  let L := AlgebraicClosure K
  have he := (pair_closed (red.extendField L) _ _).mp ((pair_extend L red x y).mpr hp)
  have h := Rep.paired_kernel_dimension (red.extendField L) (extendNull red L x)
  rw [he,vector_null] at h
  exact (Ad_dimension L y.val).symm.trans (h.trans (ad_dimension L x.val))

theorem fixes_eq :
    Fixes x y ↔ (G.model.ad x.val).ker = (diffOp y.val).ker := by
  let := G.finite_lie
  rw [fixes_iff_le]
  exact ⟨fun h => Submodule.eq_of_le_of_finrank_le h (dimension red hp).le,Eq.le⟩

theorem fixes_reverse :
    Fixes x y ↔ (diffOp y.val).ker ≤ (G.model.ad x.val).ker := by
  let := G.finite_lie
  rw [fixes_eq red hp]
  exact ⟨Eq.ge,fun h => (Submodule.eq_of_le_of_finrank_le h (dimension red hp).ge).symm⟩

theorem stabilizers_of_fixes (hf : Fixes x y) : EqualStabilizers red x y := by
  let L := AlgebraicClosure K
  have hp' := (pair_extend L red x y).mpr hp
  have hf' := (fixes_closed _ _ _ hp').mp ((fixes_extend L red x y).mpr hf)
  apply (equal_extend L red x y).mp
  rw [← (pair_closed _ _ _).mp hp']
  intro R _ _
  exact (DLine.full_stabilizers _ _ hf' R).symm

theorem tests : List.TFAE [
    Fixes x y, FixesOnTests x y,
    (G.model.ad x.val).ker = (diffOp y.val).ker,
    (G.model.ad x.val).ker ≤ (diffOp y.val).ker,
    (diffOp y.val).ker ≤ (G.model.ad x.val).ker,
    EqualStabilizers red x y,
    (LieStab red x).ideal = (GroupStab red y).ideal,
    ∀ (R : Type) [CommRing R] [Algebra K R],
      (LieStab red x).points R ≤ (GroupStab red y).points R,
    ∀ (R : Type) [CommRing R] [Algebra K R],
      (GroupStab red y).points R ≤ (LieStab red x).points R] := by
  tfae_have 1 ↔ 2 := fixes_tests x y
  tfae_have 1 ↔ 3 := fixes_eq red hp
  tfae_have 1 ↔ 4 := fixes_iff_le x y
  tfae_have 1 ↔ 5 := fixes_reverse red hp
  tfae_have 1 → 6 := stabilizers_of_fixes red hp
  tfae_have 6 ↔ 7 := equal_iff_ideal red x y
  tfae_have 6 → 8 := fun h R _ _ => (h R).le
  tfae_have 6 → 9 := fun h R _ _ => (h R).ge
  tfae_have 8 → 4 := by
    intro h
    have he := DLine.tangent_order h
    rw [LineField.atNull,coneDifferential_ker,involutionDifferential_ker] at he
    exact he
  tfae_have 9 → 5 := by
    intro h
    have he := DLine.tangent_order h
    rw [LineField.atNull,coneDifferential_ker,involutionDifferential_ker] at he
    exact he
  tfae_finish

end
end PhaseTwo.KernelField
