import CharTwo.DegreeBasic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A criterion for identifying the generic fiber of a square extension

A surjection to a domain B induces a map after base change to the
fraction field of R. If all squares in B belong to R and the two
field degrees match, this map identifies the entire generic fiber
with the fraction field of B. In particular every element of the
kernel before localization has an annihilator not in the kernel.
-/
namespace PhaseTwo.Multiplicity
open CharTwo
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {R T B : Type} [CommRing R] [CommRing T] [CommRing B]
    [IsDomain R] [IsDomain B]

theorem generic_is_field (i : R →+* B) (hi : Function.Injective i)
    (hSq : ∀ x : B, ∃ r, i r = x ^ 2)
    (c : R →+* T) (f : T →+* B) (hf : Function.Surjective f)
    (hc : ∀ r, f (c r) = i r) (D : Type) [CommRing D] [Algebra T D]
    [IsLocalization ((nonZeroDivisors R).map c.toMonoidHom) D]
    [Algebra (FractionRing R) D] [Module.Finite (FractionRing R) D]
    (hcD : ∀ r, algebraMap (FractionRing R) D (algebraMap R (FractionRing R) r) =
      algebraMap T D (c r)) (hD : Module.finrank (FractionRing R) D = Degree.degree i hi) :
    ∃ φ : D ≃+* FractionRing B, ∀ t, φ (algebraMap T D t) = algebraMap B (FractionRing B) (f t) := by
  let M := (nonZeroDivisors R).map c.toMonoidHom
  let j := algebraMap B (FractionRing B)
  have hj : Function.Injective j := IsFractionRing.injective B _
  have hu (y : M) : IsUnit ((j.comp f) y.val) := by
    obtain ⟨r,hr,he⟩ := y.property
    change c r = y.val at he
    rw [RingHom.comp_apply,← he,hc,isUnit_iff_ne_zero,map_ne_zero_iff _ hj,map_ne_zero_iff _ hi]
    exact nonZeroDivisors.ne_zero hr
  let p : D →+* FractionRing B := IsLocalization.lift hu
  have hp (t : T) : p (algebraMap T D t) = j (f t) := IsLocalization.lift_eq hu _
  let := (Degree.fieldMap i hi).toAlgebra
  have commutes : p.comp (algebraMap (FractionRing R) D) =
      algebraMap (FractionRing R) (FractionRing B) := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro r
    rw [RingHom.comp_apply,hcD,hp,hc]
    exact (Degree.fieldMap_apply i hi r).symm
  let q : D →ₐ[FractionRing R] FractionRing B :=
    { __ := p, commutes' := fun r => RingHom.congr_fun commutes r }
  have hs : Function.Surjective q.toLinearMap := by
    intro z
    obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective B z
    obtain ⟨r,hr⟩ := hSq y
    have hny := nonZeroDivisors.ne_zero hy
    have hnr : r ≠ 0 := by
      intro he
      exact pow_ne_zero 2 hny (by rw [← hr,he,map_zero])
    obtain ⟨u,hu⟩ := hf (x*y)
    let s := algebraMap R (FractionRing R) r
    have hs : s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hnr
    let e := algebraMap (FractionRing R) D
    refine ⟨algebraMap T D u * e s⁻¹,?_⟩
    change p _ = j x / j y
    have hyj : j y ≠ 0 := (map_ne_zero_iff _ hj).mpr hny
    have hpe : p (e s) = j y ^ 2 := by
      unfold e s
      rw [hcD,hp,hc,hr,map_pow]
    apply mul_right_cancel₀ (pow_ne_zero 2 hyj)
    rw [← hpe,← map_mul,mul_assoc,← map_mul,inv_mul_cancel₀ hs,map_one,mul_one,hp,hu,map_mul,hpe]
    field_simp
  let := Module.Finite.of_surjective q.toLinearMap hs
  have hk : Function.Injective q.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank (FractionRing R) D =
        Module.finrank (FractionRing R) (FractionRing B) from hD)).mpr hs
  exact ⟨RingEquiv.ofBijective p ⟨hk,hs⟩,hp⟩

end
end PhaseTwo.Multiplicity
