import CharTwo.StrongLocalization
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Finite normalization over an imperfect rational function field

The trace and Frobenius argument of `CharTwo.Normalization` works
over every normal Noetherian base with finite iterated Frobenius.
For the polynomial ring in the homotopy parameter that finiteness
follows by localization from a polynomial ring over the ground field.
-/
namespace PhaseTwo.Parity
noncomputable section
open CharTwo CharTwo.Vertex.FRegular Polynomial
set_option autoImplicit false

/-- The finiteness hypothesis used for normalization. -/
def FinitePowers (R : Type) [CommRing R] [CharP R 2] : Prop :=
  ∀ n : ℕ, (iterateFrobenius R 2 n).Finite

theorem polynomial_fractions (R F : Type) [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] :
    Fractions (Polynomial.mapRingHom (algebraMap R F)) := by
  let f := algebraMap R F
  let g := Polynomial.mapRingHom f
  have hi : Function.Injective f := IsFractionRing.injective R F
  refine ⟨Polynomial.map_injective _ hi,?_⟩
  intro p
  change ∃ a x : R[X], IsUnit (g a) ∧ g a * p = g x
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,x,ha,hx⟩ := hp
    obtain ⟨b,y,hb,hy⟩ := hq
    refine ⟨a*b,b*x+a*y,by rw [map_mul]; exact ha.mul hb,?_⟩
    rw [map_mul,mul_add,map_add,map_mul,map_mul,← hx,← hy]
    ring
  | monomial n c =>
    obtain ⟨r,d,hd,he⟩ := IsFractionRing.div_surjective R c
    have hu : IsUnit (f d) := isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero hd))
    have h₁ : f d * c = f r := by
      rw [← he]; exact mul_div_cancel₀ _ hu.ne_zero
    refine ⟨C d,monomial n r,?_,?_⟩
    · change IsUnit (Polynomial.map f (C d))
      rw [map_C]
      exact hu.map C
    change Polynomial.map f (C d) * monomial n c = Polynomial.map f (monomial n r)
    rw [map_C,map_monomial,C_mul_monomial,h₁]

theorem finite_polynomial_powers (k R F : Type) [Field k] [IsAlgClosed k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] [CharP R 2]
    [Field F] [Algebra R F] [IsFractionRing R F] [CharP F 2] :
    FinitePowers F[X] := by
  intro n
  let : Algebra.FiniteType k R[X] := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k R) (inferInstance : Algebra.FiniteType R R[X])
  exact Push.finite_iff.mp (Push.finite_of_fractions (polynomial_fractions R F) n
    (Push.finite_iff.mpr (Normalization.finite_power k n)))

section
variable {R : Type} [CommRing R] [IsDomain R] [CharP R 2]
    (K L : Type) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Module.Finite K L]

include K

/-- Inseparable extension of the trace argument. This is the normal
Noetherian version of `CharTwo.Normalization.finite_of_powers`. -/
theorem finite_integral_closure [IsNoetherianRing R] [IsIntegrallyClosed R]
    (hF : FinitePowers R) : Module.Finite R (integralClosure R L) := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap R K) 2 (by decide)
  let := CharP.of_ringHom_of_ne_zero (algebraMap R L) 2 (by decide)
  let E := separableClosure K L
  obtain ⟨n,h⟩ := Normalization.uniform_power E
  let : IsScalarTower R E L := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [IsScalarTower.algebraMap_apply R K L,IsScalarTower.algebraMap_apply R K E,
      IsScalarTower.algebraMap_apply K E L])
  let B := integralClosure R E
  let D := integralClosure R L
  have hf : Module.Finite R B := IsIntegralClosure.finite R K E B
  let g : L →+* E := (iterateFrobenius L 2 n).codRestrict E h
  have hg (x : L) : algebraMap E L (g x) = x ^ (2^n) := rfl
  let k : D →+* B := g.restrict D B (fun x hx => by
    apply IsIntegral.tower_bot (algebraMap E L).injective
    rw [hg]
    exact (show IsIntegral R x from hx).pow _)
  have hi : Function.Injective k := by
    intro x y he
    apply Subtype.ext
    apply iterateFrobenius_inj L 2 n
    exact congrArg (fun b : B => algebraMap E L b.val) he
  have hc : k.comp (algebraMap R D) = (algebraMap R B).comp (iterateFrobenius R 2 n) := by
    apply RingHom.ext
    intro r
    apply Subtype.ext
    apply (algebraMap E L).injective
    change algebraMap E L (g (algebraMap R L r)) =
      algebraMap E L (algebraMap R E (iterateFrobenius R 2 n r))
    rw [← IsScalarTower.algebraMap_apply,hg,iterateFrobenius_def,map_pow]
  apply RingHom.finite_algebraMap.mp
  apply Normalization.finite_of_injection (g := k) _ hi
  rw [hc]
  exact (RingHom.finite_algebraMap.mpr hf).comp (hF n)

omit [IsDomain R] in
theorem dedekind_closure [IsDedekindDomain R] (hF : FinitePowers R) :
    IsDedekindDomain (integralClosure R L) := by
  let D := integralClosure R L
  let : IsFractionRing D L := IsIntegralClosure.isFractionRing_of_finite_extension R K L D
  let : Module.Finite R D := finite_integral_closure K L hF
  let : Algebra.FiniteType R D := Module.Finite.finiteType D
  let : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing R D
  exact (isDedekindDomain_iff D L).mpr ⟨inferInstance,inferInstance,inferInstance,
    fun {x} hx => ⟨⟨x,isIntegral_trans (R := R) x hx⟩,rfl⟩⟩

end
end
end PhaseTwo.Parity
