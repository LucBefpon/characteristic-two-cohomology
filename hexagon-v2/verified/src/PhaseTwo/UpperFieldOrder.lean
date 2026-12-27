import PhaseTwo.UpperFieldSupport
import PhaseTwo.HeightSplittingField

/-! # Highest-vector support also detects the order filtration -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}

open CharTwo.Symbol CharTwo.Extension.ConstantRees ABDegree
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag}
    {d : F.Data} (red : G.Reductive) (a : d.UpperIso (G.extUntwist red.smooth))

theorem tail_stable (q : ℕ) : Weights.Stable (G.extUntwist red.smooth).rep.onPoints
    (Untwist.sub (extTail G q)) := by
  intro g x hx j hj
  have hp : projector G j x = 0 := hx j hj
  have he := (retract_ext red j).act g x
  rw [hp,map_zero] at he
  exact he

theorem ext_tail (q : ℕ) (x : (G.extUntwist red.smooth).upperFixed F) :
    x.val.val ∈ extTail G q ↔ ∀ i, (a.equiv x).coeff i ≠ 0 → q ≤ d.degree i.val := by
  refine support a _ (tail_stable red q) (fun i => q ≤ d.degree i.val) ?_ x
  intro i c hc
  let z := (a.monomial i c).val
  let k := (d.degree i.val).toNat
  have hk : d.degree i.val = k := (Int.toNat_of_nonneg (d.degree_nonneg i)).symm
  have hp : z ∈ piece G k :=
    HeightKernel.highest_homogeneous red d (a.monomial_highest i c) hk
  constructor
  · intro hz
    by_contra! hlt
    have he : projector G k z = 0 := hz k (by omega)
    rw [projector_fixes G k _ hp] at he
    exact a.monomial_ne i hc he
  intro hle j hj
  have hz : z.val ∈ G.extGrading.space (k : ℤ) := by
    simpa only [AffineGroup.extGrading,AffineGroup.extDegree_nat] using
      (show z.val ∈ G.FirstExtq k from hp)
  change G.extInternal.proj (j : ℤ) z.val = 0
  rw [G.extInternal.on_pure hz,ite_eq_right (by omega)]

include red in
omit [IsAlgClosed K] in
theorem tail_scalar (L : Type) [Field L] [Algebra K L] [CharP L 2] (q : ℕ) (x : G.FirstExt) :
    G.scalarExt L x ∈ extTail (G.extendField L) q ↔ x ∈ extTail G q := by
  rw [← (splitting_spec (red.extendField L)).mem_F_iff,← (splitting_spec red).mem_F_iff,
    splitting_scalar red L,← G.scalarT_F L]
  exact (G.scalarT_extends L).map_mem_iff

end PhaseTwo.UpperField
