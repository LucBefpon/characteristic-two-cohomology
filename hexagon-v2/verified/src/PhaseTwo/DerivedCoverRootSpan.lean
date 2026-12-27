import PhaseTwo.DerivedCoverPerfect

/-!
# The finite-index root lattice of a perfect reductive group
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Highest CharTwo.PhaseTwo.AC CharTwo.AffineGroup.Cartier
open _root_.PhaseTwo.Derived

variable {F : G.Flag} {d : F.Data} {a : F.P}

open CharTwo.PhaseTwo

theorem root_multiple (hi : Function.Injective (restriction d)) (a : F.P) :
    ∃ v : Node d → ℤ, AC.rootSum d v = (cartanMatrix d).det • a := by
  let M := (cartanMatrix d).transpose
  let v := M.cramer (restriction d a)
  refine ⟨v,hi ?_⟩
  have hm : M.mulVec v = (cartanMatrix d).det • restriction d a := by
    rw [show v = M.cramer _ from rfl,Matrix.mulVec_cramer]
    rw [show M = (cartanMatrix d).transpose from rfl,Matrix.det_transpose]
  rw [map_zsmul,← hm]
  funext i
  change Lattice.pair (AC.rootSum d v) (d.coroot i.val) = ∑ j, cartan d j i * v j
  rw [AC.rootSum,sum_pair]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_pair,mul_comm]; rfl

theorem root_multiple_pos [IsAlgClosed K] (hi : Function.Injective (restriction d)) (hs : d.RootSupport) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : F.P, ∃ v : Node d → ℤ, AC.rootSum d v = (n:ℤ) • a := by
  let t := (cartanMatrix d).det
  have hp : 0 < t^2 := sq_pos_of_ne_zero (det_ne_zero hs)
  have he := Int.toNat_of_nonneg hp.le
  refine ⟨(t^2).toNat,by omega,fun a => ?_⟩
  rw [he,sq,mul_smul]
  exact root_multiple hi _

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem torus_from_coroots (red : G.Reductive) (hp : _root_.commutator (G.Point K) = ⊤)
    (d : F.Data) : Function.Surjective (corootProduct d K) := by
  intro t
  have h : F.T.τ t ∈ (scTorusMap d K).range := by
    rw [← derived_torus red d,derived_range red,hp]
    exact ⟨Subgroup.mem_top _,⟨t,rfl⟩⟩
  obtain ⟨z,hz⟩ := h
  rw [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground] at hz
  exact ⟨z,F.T.injective hz⟩

theorem restriction_injective (red : G.Reductive) (hp : _root_.commutator (G.Point K) = ⊤)
    (d : F.Data) : Function.Injective (restriction d) := by
  intro a b he
  by_contra h
  obtain ⟨t,ht⟩ := CharTwo.Lattice.separate (K := K) h
  obtain ⟨z,rfl⟩ := torus_from_coroots red hp d t
  exact ht (by rw [coroot_character,coroot_character,he])

end
end PhaseTwo.DerivedCover

