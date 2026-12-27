import PhaseTwo.ManuscriptSteinbergPositiveTangent

/-! # The connected stabilizer has exactly the expected tangents -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol CharTwo.Projective
namespace Flags
variable {T : G.Torus r} {η : Lattice r} {π : CharTwo.Symbol.Action K (G.Point K) M}
  {D : Set M} {H J : Subgroup (G.Point K)}

variable [Algebra.FiniteType K A]

theorem lie_bound (b : G.Point K) (hb : ∀ a ∈ H, b⁻¹ * a * b ∈ J) :
    Module.finrank K (subgroupLie H) ≤ Module.finrank K (subgroupLie J) := by
  let := finiteLie G
  let l := (localAd b⁻¹).comp (subgroupLie H).subtype
  have hl (x : subgroupLie H) : l x ∈ subgroupLie J := by
    intro a ha
    change (localAd b⁻¹ x.val).val.lin a = 0
    rw [localAd,Hom.tangent_apply,inv_inv]
    apply x.property
    intro t ht
    rw [← Hom.point_eval,conjugate_at]
    exact ha _ (hb t ht)
  have hi : Function.Injective (l.codRestrict _ hl) := by
    intro x y he
    exact Subtype.ext ((localAdEquiv b⁻¹).injective (congrArg Subtype.val he))
  exact LinearMap.finrank_le_finrank_of_injective hi

variable [IsAlgClosed K]

theorem neutral_lie (g : Geometry d) (h : LineOrbit π D) {x : M} (hx : x ∈ D)
    (hn : x ≠ 0) (hH : F.T.half d.twiceRho ≤ Projective.line π x) :
    subgroupLie (neutral (Projective.line π x)) = subgroupLie (F.T.half d.twiceRho) := by
  let := finiteLie G
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact Hull.lie_le (subset_neutral hH (F.T.half_connected _) (F.T.half _).one_mem)
  obtain ⟨b,hb⟩ := h.conjugacy (h.borel hx hn) F.positive
  exact le_trans (lie_bound b fun a ha => (hb a).mp ha) (Submodule.finrank_mono (positive_lie g))

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem tangent_intersection [Infinite K] {v : G.lie}
    (hh : v ∈ subgroupLie (T.half η)) (hu : v ∈ subgroupLie (T.rising (-η))) : v = 0 := by
  have ht : v ∈ subgroupLie T.τ.range := by
    intro a ha
    have ha' : a ∈ Hull.ideal T.τ.range := ha
    rw [← T.half_ideal_sum η] at ha'
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha'
    rw [map_add,hh b hb,Hull.lie_le (T.rising_half _) hu c hc,add_zero]
  apply Subtype.ext
  apply Dual.ext
  intro a
  let b := T.diagonal_split.proj 0 a
  have hb : v.val.lin b = 0 := by
    have hz := hu (b - algebraMap K A (G.ε b)) (fun y hy => by
      rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply]
      exact sub_eq_zero.mpr (T.rising_test.mp hy 0 _ (T.diagonal_split.weight_proj _ _)
        (by rw [zero_pair])))
    rwa [map_sub,Algebra.algebraMap_eq_smul_one,map_smul,((mem_lie _).mp v.property).one,
      smul_zero,sub_zero] at hz
  have he := ht (a-b) (by
    rintro _ ⟨t,rfl⟩
    rw [map_sub,show (T.τ t).eval b = _ from T.torus_projection t a,sub_self])
  rw [map_sub,hb,sub_zero] at he
  exact he


end Flags

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
