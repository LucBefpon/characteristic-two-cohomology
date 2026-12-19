import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.FieldTheory.IsAlgClosed.Basic
import CharTwo.FamilyPoint

/-!
# Scheme fibers of an algebra over the affine line
Use the residue field of the prime ideal in the polynomial ring.
At a rational point the comparison target is the tensor product
for the actual evaluation algebra used in the family construction.
-/
namespace CharTwo.Family
noncomputable section
open scoped TensorProduct
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
variable {K R : Type} [Field K] [CommRing R] [Algebra (Polynomial K) R]


abbrev fiberAt (R : Type) [CommRing R] [Algebra (Polynomial K) R]
    (P : PrimeSpectrum (Polynomial K)) := P.asIdeal.ResidueField ⊗[Polynomial K] R

abbrev fiberPoint (R : Type) [CommRing R] [Algebra (Polynomial K) R] (c : K) :=
  letI := point c
  K ⊗[Polynomial K] R

theorem linear_of_prime [IsAlgClosed K] (P : PrimeSpectrum (Polynomial K))
    (h : P.asIdeal ≠ ⊥) : ∃ c : K, P.asIdeal = Ideal.span {X-C c} := by
  let p := Submodule.IsPrincipal.generator P.asIdeal
  have hp : Ideal.span {p} = P.asIdeal := Ideal.span_singleton_generator _
  have hn : p ≠ 0 := fun he => h (hp.symm.trans (Ideal.span_singleton_eq_bot.mpr he))
  have hi : Irreducible p := ((Ideal.span_singleton_prime hn).mp
    (by rw [hp]; exact P.isPrime)).irreducible
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_root p (by rw [IsAlgClosed.degree_eq_one_of_irreducible K hi]; simp)
  exact ⟨c,hp.symm.trans (Ideal.span_singleton_eq_span_singleton.mpr
    ((prime_X_sub_C c).irreducible.associated_of_dvd hi (dvd_iff_isRoot.mpr hc)).symm)⟩

theorem linear_unique (P : PrimeSpectrum (Polynomial K)) {c d : K}
    (hc : P.asIdeal = Ideal.span {X-C c}) (hd : P.asIdeal = Ideal.span {X-C d}) : c = d := by
  have h : X-C c ∈ RingHom.ker (evalRingHom d) := by
    rw [ker_evalRingHom, ← hd, hc]
    exact Ideal.subset_span (Set.mem_singleton _)
  change eval d (X-C c) = 0 at h
  rw [eval_sub, eval_X, eval_C] at h
  exact (sub_eq_zero.mp h).symm

theorem point_kernel (c : K) :
    letI := point c
    RingHom.ker (algebraMap (Polynomial K) K) = Ideal.span {X-C c} := by
  let := point c
  exact ker_evalRingHom c

theorem point_not_zero (c : K) : (Ideal.span {X-C c} : Ideal (Polynomial K)) ≠ ⊥ :=
  fun h => X_sub_C_ne_zero c (Ideal.span_singleton_eq_bot.mp h)

end
end CharTwo.Family
