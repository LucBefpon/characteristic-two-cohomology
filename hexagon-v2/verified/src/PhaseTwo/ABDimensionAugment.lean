import PhaseTwo.ABDimensionWeights

/-! # Augmentation of the integral scheme character -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Symbol
variable {K A M : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag}
    [Infinite K] (d : F.Data) (V : G.Representation M) (U : Submodule K M)


def augmentation (P : Type) : AddMonoidAlgebra ℤ P →+ ℤ :=
  (Finsupp.liftAddHom fun _ : P => AddMonoidHom.id ℤ).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem augmentation_eq {P : Type} (z : AddMonoidAlgebra ℤ P) (S : Finset P)
    (hs : z.coeff.support ⊆ S) :
    augmentation P z = ∑ a ∈ S, z.coeff a := by
  change z.coeff.sum (fun _ c => c) = _
  exact Finsupp.sum_of_support_subset _ hs _ (fun _ _ => rfl)

/-- Every multiplicity is taken with the Laurent character on the full torus scheme. -/
theorem augmentation_integralChar (fin : Module.Finite K U)
    (h : Weights.Stable (Representation.onPoints V) U) :
    augmentation F.P (d.integralChar V U fin) = (Module.finrank K U : ℤ) := by
  classical
  let S := (d.weight_support V U fin).toFinset
  have hout (a : F.P) (ha : a ∉ S) : slice d V U a = ⊥ :=
    Classical.byContradiction fun hn => ha ((Set.Finite.mem_toFinset _).mpr hn)
  have hs : (d.integralChar V U fin).coeff.support ⊆ S := by
    intro a ha
    by_contra hn
    apply Finsupp.mem_support_iff.mp ha
    rw [d.integralChar_coeff]
    change (Module.finrank K (slice d V U a) : ℤ) = 0
    rw [hout a hn,Module.finrank_zero_of_subsingleton,Nat.cast_zero]
  rw [augmentation_eq _ S hs,finrank_weights d V U h S hout,Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ => d.integralChar_coeff _ _ _ _

theorem augmentation_integralCharOf (fin : Module.Finite K M) :
    augmentation F.P (d.integralCharOf V fin) = (Module.finrank K M : ℤ) := by
  unfold AffineGroup.Flag.Data.integralCharOf
  rw [augmentation_integralChar d V ⊤ _ (fun _ _ _ => trivial),finrank_top]

end
end PhaseTwo.ABDimension
