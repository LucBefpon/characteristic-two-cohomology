import Char2AtlasAction
import CharTwo.SymbolPGLHopf
import CharTwo.ScalarReductive

/-!
The generic coaction on the common function field and its computation
after specialization. We never evaluate a fraction at a zero denominator.
We first descend a multiplied identity from Frac(E ⊗ A) to E ⊗ A.
-/
namespace Char2Atlas
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (translate translate_base)
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E A R : Type} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {T : Subalgebra K E}

theorem productDomain [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    (E : Type) [Field E] [Algebra K E] : IsDomain (E ⊗[K] A) := by
  let := charP_of_injective_algebraMap (algebraMap K E).injective 2
  exact (red.extendField E).domain

namespace Product
local notation "tmap" => Algebra.TensorProduct.map
local notation "ev" => AffineGroup.specialize

theorem specialize_map (i : R →ₐ[K] E) (g : G.Point K) (t : R ⊗[K] A) :
    ev E g (tmap i (AlgHom.id K A) t) = i (ev R g t) := by
  rw [specialize_apply, specialize_apply]
  exact Bar.FiniteGroup.slice_map _ i.toLinearMap _

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

def coact (X : G.AlgebraAction R) (E : Type) [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] : R →ₐ[K] E ⊗[K] A :=
  (tmap (IsScalarTower.toAlgHom K R E) (AlgHom.id K A)).comp X.ρ

omit [IsFractionRing R E] in
theorem specialize_coact (g : G.Point K) (x : R) :
    ev E g (coact X E x) = algebraMap R E (X.act g x) :=
  specialize_map (IsScalarTower.toAlgHom K R E) g (X.ρ x)

theorem coact_inj (X : G.AlgebraAction R) (E : Type) [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] :
    Function.Injective (coact X E) := by
  intro a b h
  have e := congrArg (ev E (1 : G.Point K)) h
  rw [specialize_coact, specialize_coact, X.act_one] at e
  exact IsFractionRing.injective R E e

variable [IsDomain (E ⊗[K] A)]

local notation "Q" => FractionRing (E ⊗[K] A)
local notation "ι" => algebraMap (E ⊗[K] A) Q

def rational (X : G.AlgebraAction R) (E : Type) [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] [IsDomain (E ⊗[K] A)] :
    E →+* FractionRing (E ⊗[K] A) :=
  IsFractionRing.lift (g := (algebraMap (E ⊗[K] A) _).comp (coact X E).toRingHom)
    ((IsFractionRing.injective _ _).comp (coact_inj X E))

theorem rational_base (a : R) :
    rational X E (algebraMap R E a) = ι (coact X E a) := by
  unfold rational
  rw [IsFractionRing.lift_algebraMap]
  rfl

def chart (T : Subalgebra K E) (A : Type) [CommRing A] [Algebra K A] :
    (T ⊗[K] A) →+* FractionRing (E ⊗[K] A) :=
  (algebraMap _ _).comp (tmap T.val (AlgHom.id K A)).toRingHom

omit [IsDomain (E ⊗[K] A)] in
theorem chart_inj : Function.Injective (chart T A) :=
  (IsFractionRing.injective (E ⊗[K] A) Q).comp
    (PGL2.tensor_injective (f := T.val) (g := AlgHom.id K A)
      Subtype.val_injective (fun _ _ h => h))

theorem specialize_rational {z : E} {a b : T ⊗[K] A}
    (h : rational X E z * chart T A b = chart T A a) (g : G.Point K) :
    translate X E g z * (ev T g b : E) = ev T g a := by
  obtain ⟨u, v, hv, e⟩ := IsFractionRing.div_surjective R z
  have hv' : algebraMap R E v ≠ 0 := (IsLocalization.map_units E (⟨v, hv⟩ : nonZeroDivisors R)).ne_zero
  have hzu : z * algebraMap R E v = algebraMap R E u := by
    rw [← e, div_mul_cancel₀ _ hv']
  have he : coact X E u * tmap T.val (AlgHom.id K A) b =
      coact X E v * tmap T.val (AlgHom.id K A) a := by
    apply IsFractionRing.injective (E ⊗[K] A) Q
    rw [map_mul, map_mul, ← rational_base, ← rational_base, ← hzu, map_mul]
    change rational X E z * rational X E (algebraMap R E v) * chart T A b =
      rational X E (algebraMap R E v) * chart T A a
    rw [mul_comm (rational X E z), mul_assoc, h]
  have eq := congrArg (ev E g) he
  rw [map_mul, map_mul, specialize_coact, specialize_coact, specialize_map, specialize_map,
    ← translate_base, ← translate_base, ← hzu, map_mul] at eq
  apply mul_left_cancel₀ ((map_ne_zero (translate X E g)).mpr hv')
  rw [← mul_assoc, mul_comm _ (translate X E g z)]
  exact eq

/-- Inclusion of the actual product local ring in the generic field. -/
theorem unit_chart (p : PrimeSpectrum (T ⊗[K] A)) (b : p.asIdeal.primeCompl) :
    IsUnit (chart T A b) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  have hb : b.val = 0 := chart_inj (h.trans (map_zero _).symm)
  exact b.property (hb.symm ▸ p.asIdeal.zero_mem)

def localIn (p : PrimeSpectrum (T ⊗[K] A)) :
    Localization.AtPrime p.asIdeal →+* Q := IsLocalization.lift (unit_chart p)

theorem localIn_base (p : PrimeSpectrum (T ⊗[K] A)) (u : T ⊗[K] A) :
    localIn p (algebraMap _ _ u) = chart T A u := IsLocalization.lift_eq _ _

end Product
end
end Char2Atlas
