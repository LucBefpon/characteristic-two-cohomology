import PhaseTwo.OrbitFieldGradedLocalSmoothOrbit
import PhaseTwo.OrbitFieldCompatible

/-! # A rational point whose orbit is dense in an orbit form is regular -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open CharTwo.AffineGroup OrbitField OrbitFieldLength

variable {G : AffineGroup K A} {C D : Type} [CommRing C] [Algebra L C]
    [CommRing D] [Algebra L D] {i : B →+* C}
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    {Z : (G.extendField L).AlgebraAction D} {π : C →ₐ[L] D}

theorem dense_lift (w : Presentation X Y i n Z π) (p : (B ⧸ n) →ₐ[K] K)
    (hd : Orbit.ideal X (p.comp (Ideal.Quotient.mkₐ K n)) = n) :
    Function.Injective (Z.orbitAt (lift w.scalar_quotient p)) := by
  have ha : Function.Injective (w.action.orbitAt p) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K n y
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have e : (w.action.orbitAt p).comp (Presentation.restriction K n) =
        X.orbitAt (p.comp (Ideal.Quotient.mkₐ K n)) := by
      unfold AlgebraAction.orbitAt
      rw [w.equivariant]
      rfl
    have he : b ∈ Orbit.ideal X (p.comp (Ideal.Quotient.mkₐ K n)) := by
      change X.orbitAt _ b = 0
      rw [← e]
      exact hy
    rwa [hd] at he
  have he := ideal_map w.scalar_quotient w.point (lift_apply w.scalar_quotient p)
  rw [RingHom.injective_iff_ker_eq_bot] at ha
  change RingHom.ker (w.action.orbitAt p).toRingHom = ⊥ at ha
  rw [ha,Ideal.map_bot] at he
  exact (RingHom.injective_iff_ker_eq_bot _).mpr he.symm

theorem regular_form [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K B]
    [Algebra.FiniteType L D] [IsDomain D] (sep : (G.extendField L).separating)
    (w : Presentation X Y i n Z π) (p : (B ⧸ n) →ₐ[K] K)
    (hd : Orbit.ideal X (p.comp (Ideal.Quotient.mkₐ K n)) = n) : Regular p :=
  (regular_base w.scalar_quotient p).mpr (regular_dense sep Z _ (dense_lift w p hd))

end
end PhaseTwo.OrbitFieldGradedLocal
