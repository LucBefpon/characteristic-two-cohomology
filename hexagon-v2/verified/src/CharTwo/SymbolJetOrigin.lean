import CharTwo.SymbolSubgroupPoints
import CharTwo.SymbolJet

/-!
# The residue field and units of a finite jet algebra

A jet with nonzero constant term is a unit. A map from a domain
to a jet algebra which is generically injective on residues thus
extends over the fraction field.
-/
namespace CharTwo.Symbol.Jets
open Polynomial AffineGroup
noncomputable section
set_option autoImplicit false

variable (K : Type) [Field K] {L : Type} [Field L] [Algebra K L] {n : ℕ}

def constant (L : Type) [Field L] [Algebra K L] (n : ℕ) : L →ₐ[K] Trunc L n :=
  (cut K n).comp CAlgHom

def origin (L : Type) [Field L] [Algebra K L] (hn : 0 < n) : Trunc L n →ₐ[K] L :=
  Ideal.Quotient.liftₐ _ (Arc.atScalar L (0 : K)) (by
    intro x hx
    rw [Arc.atScalar_zero]
    exact X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hx) 0 hn)

theorem origin_cut (hn : 0 < n) (p : L[X]) :
    origin K L hn (cut K n p) = p.coeff 0 := Arc.atScalar_zero _

theorem origin_constant (hn : 0 < n) (x : L) :
    origin K L hn (constant K L n x) = x := Arc.atScalar_C _ _

theorem truncate_constant (n : ℕ) (x : L) :
    truncate K n (constant K L (n+1) x) = constant K L n x := rfl

theorem origin_nilpotent (hn : 0 < n) {x : Trunc L n} (hx : origin K L hn x = 0) :
    IsNilpotent x := by
  obtain ⟨p,rfl⟩ := cut_surjective (K := K) n x
  rw [origin_cut] at hx
  exact ⟨n,by rw [← map_pow,cut_zero_iff]; exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr hx) _⟩

theorem unit_of_origin (hn : 0 < n) {x : Trunc L n} (hx : origin K L hn x ≠ 0) :
    IsUnit x := by
  let c := origin K L hn x
  have hu := origin_nilpotent K hn (x := constant K L n c⁻¹ * x - 1) (by
    rw [map_sub,map_mul,origin_constant,map_one,inv_mul_cancel₀ hx,sub_self])
  have he := hu.isUnit_one_add
  rw [add_sub_cancel] at he
  exact isUnit_of_mul_isUnit_right he

variable {K} {D : Type} [CommRing D] [IsDomain D] [Algebra K D]

theorem extend_generic (hn : 0 < n) (f : D →ₐ[K] Trunc L n)
    (hf : Function.Injective ((origin K L hn).comp f)) :
    ∃ g : FractionRing D →ₐ[K] Trunc L n, ∀ a : D, g (algebraMap D _ a) = f a := by
  have hu (x : nonZeroDivisors D) : IsUnit (f x) := by
    apply unit_of_origin K hn
    exact fun he => nonZeroDivisors.ne_zero x.property
      (hf (he.trans (map_zero ((origin K L hn).comp f)).symm))
  exact ⟨IsLocalization.liftAlgHom (M := nonZeroDivisors D) (f := f) hu,fun a => by
    rw [IsLocalization.liftAlgHom_apply]
    exact IsLocalization.lift_eq (M := nonZeroDivisors D) (S := FractionRing D) _ _⟩

end
end CharTwo.Symbol.Jets
