import CharTwo.RankOrbit
import CharTwo.DegreeBasic
import CharTwo.BarJacobsonFraction

/-!
# Degree of the field of infinitesimal invariants

For a dense orbit, the field degree over the fraction field of the
invariant ring is two to the differential rank. The rank is evaluated
at the given orbit point. The domain need not be normal.
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
open Rank
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} (Y : G.AlgebraAction R) (y : R →ₐ[K] K)

open Jacobson Degree
variable [CharP K 2] [Algebra.FiniteType K A] [IsDomain R]
    {B : Type*} [CommRing B] [IsDomain B]

theorem dense_degree (f : B →+* R) (hf : Function.Injective f)
    (hi : ∀ x, x ∈ Set.range f ↔ x ∈ Y.lieInvariants)
    (dense : ∀ a, (∀ g : G.Point K, g.eval (Y.orbitAt y a) = 0) → a = 0) :
    degree f hf = 2 ^ Module.finrank K (LinearMap.range (Y.orbitDifferential y)) := by
  let : CharP R 2 := charP_of_injective_ringHom (algebraMap K R).injective _
  let := Y.fieldOperators_finite (FractionRing R)
  rw [← Y.fieldOperators_rank y (FractionRing R) dense]
  exact (fraction_degree (FractionRing R) f hf Y.operatorsOnRing Y.operatorsOnRing_leibniz hi
    Y.operatorsOnRing_square Y.operatorsOnRing_bracket).2

theorem dense_first_degree
    (dense : ∀ a, (∀ g : G.Point K, g.eval (Y.orbitAt y a) = 0) → a = 0) :
    degree Y.firstInvariants.val.toRingHom Subtype.val_injective =
      2 ^ Module.finrank K (LinearMap.range (Y.orbitDifferential y)) := by
  apply Y.dense_degree y _ _ _ dense
  intro x
  rw [← Y.first_eq_lie]
  exact ⟨fun ⟨a,ha⟩ => ha ▸ a.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩

end
end CharTwo.AffineGroup.AlgebraAction

#print axioms CharTwo.AffineGroup.AlgebraAction.dense_first_degree
