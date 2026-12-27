import PhaseTwo.OrbitFieldGradedLocalSmooth
import PhaseTwo.OrbitFieldIdeal
import CharTwo.SymbolPairTranslation

/-! # Regularity on dense orbits and descent at rational points -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open Chart CharTwo.AffineGroup CharTwo.ExtensionA204.IntegrationDischarge
open OrbitFieldLength

variable [Algebra.FiniteType K B] [Algebra.FiniteType K A]

theorem regular_jet {f : A →ₐ[K] B} {p : B →ₐ[K] K} (h : JetAt f p) :
    Regular (p.comp f) ↔ Regular p := by
  let := RingHom.ker_isMaximal_of_surjective _ (point_surj (p.comp f))
  let := RingHom.ker_isMaximal_of_surjective _ (point_surj p)
  obtain ⟨d,e,he⟩ := (point_rational (p.comp f)).hasMultiplicity (point_proper _)
  have he' : HasMultiplicity K (RingHom.ker p) d e := ⟨he.1,by rw [← h.hilbert]; exact he.2⟩
  unfold Regular
  rw [he.krull (point_rational _),he'.krull (point_rational _),h.same_dimension]

theorem regular_base {C : Type} [CommRing C] [Algebra L C] [Algebra.FiniteType L C]
    {i : B →+* C} (s : Scalar.Extends K L i) (p : B →ₐ[K] K) :
    Regular p ↔ Regular (lift s p) := by
  unfold Regular
  rw [dimension_base s p,tangent_base s p]

theorem regular_away [CharP K 2] [IsAlgClosed K] [IsDomain B]
    (p : B →ₐ[K] K) {t : B} (ht : p t ≠ 0) (hs : Rep.InfSmooth K (Localization.Away t)) :
    Regular p := by
  let := loc_type K t
  let : IsDomain (Localization.Away t) := by
    apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers t)
    rintro _ ⟨k,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (fun h => ht (h ▸ map_zero p)))
  have hu := isUnit_iff_ne_zero.mpr ht
  have hr := (regular_jet (loc_jet (awayLiftAlgHom p hu))).mpr (regular_of_smooth _ hs)
  rwa [loc_eval] at hr

variable {G : AffineGroup K A}

omit [Algebra.FiniteType K A] in
theorem regular_dense [CharP K 2] [IsAlgClosed K] [IsDomain B]
    (sep : G.separating) (X : G.AlgebraAction B) (p : B →ₐ[K] K)
    (hd : Function.Injective (X.orbitAt p)) : Regular p := by
  obtain ⟨t,ht,hs⟩ := smooth_open (K := K) (A := B)
  obtain ⟨g,hg⟩ : ∃ g : G.Point K, g.eval (X.orbitAt p t) ≠ 0 := by
    by_contra! h
    exact ht (hd (sep fun g => by rw [h,map_zero,map_zero]))
  rw [X.orbitAt_eval] at hg
  exact (regular_jet (JetAt.of_equiv (Isomorphism.actEquiv X g⁻¹) p)).mp
    (regular_away _ hg hs)

end
end PhaseTwo.OrbitFieldGradedLocal
