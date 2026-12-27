import PhaseTwo.ABDimensionAugment

/-! # Numerical specialization of the scheme character identity -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {E : Type} [Field E] [Algebra K E]
open CharTwo.Symbol
variable [IsAlgClosed K] {F : G.Flag} (d : F.Data) (red : G.Reductive)


theorem augmentation_extChar (q : ℕ) :
    augmentation F.P (d.extChar red q) = (Module.finrank K (G.FirstExtq q) : ℤ) := by
  unfold AffineGroup.Flag.Data.extChar
  have fin := ABDegree.finite_piece red q
  have st := (ABDegree.retract_ext red q).stable (fun _ _ _ => trivial)
  exact (augmentation_integralChar d _ _ _ st).trans (congrArg Nat.cast (Untwist.finrank _))

theorem augmentation_nablaChar (i : d.Λ) :
    augmentation F.P (d.nablaChar red i) = (Module.finrank K (d.nabla i.val) : ℤ) :=
  augmentation_integralCharOf d _ _

include red in
/-- The numerical coefficient formula for any enumeration of the correct fibre. -/
theorem finrank_sum (q : ℕ) (S : Finset d.Λ) (hs : ∀ i, i ∈ S ↔ d.charDegree i = q) :
    Module.finrank K (G.FirstExtq q) = ∑ i ∈ S, Module.finrank K (d.nabla i.val) := by
  apply Nat.cast_injective (R := ℤ)
  rw [← augmentation_extChar d red q, d.extChar_eq red q S hs, map_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => augmentation_nablaChar d red i

/-- The entire series comparison with natural number coefficients. -/
theorem series_closed :
    Formal.sum (fun q => Module.finrank K (G.FirstExtq q)) id Formal.locallyFinite_id =
    Formal.sum (fun i : d.Λ => Module.finrank K (d.nabla i.val)) d.charDegree
      (d.charDegree_finite red) := by
  apply Formal.ext
  intro q
  let S := (d.charDegree_finite red q).toFinset
  have hs : ∀ i, i ∈ S ↔ d.charDegree i = q := fun i => Set.Finite.mem_toFinset _
  rw [Formal.coefficient_id,Formal.coefficient _ _ _ q S hs]
  exact finrank_sum d red q S hs

end
end PhaseTwo.ABDimension
