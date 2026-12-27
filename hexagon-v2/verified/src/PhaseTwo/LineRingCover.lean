import PhaseTwo.LineRingGeometric
import PhaseTwo.SquareCoverTensor

/-!
# The finite cover representing existence of an integrating polynomial

The cover is taken on the parameter algebra, before forming its polynomial
algebra. Its universal property allows arbitrary reduced coefficient rings.
-/
namespace PhaseTwo.LineRing
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
attribute [local instance] polynomial_reduced
variable (red : G.Reductive) (p : G.Cone →ₐ[K] R)

abbrev Cover := ↥(RootExtension.adjoin K (scalars red p : Set R))

def toCover : R →ₐ[K] Cover red p := RootExtension.inclusion K (scalars red p : Set R)

theorem finite : (toCover red p).Finite :=
  RootExtension.finite K _ (scalars red p).finite_toSet

theorem universal : SquareCover.Universal (toCover red p).toRingHom :=
  SquareCover.universal K (SquareCover.roots K _)

theorem exponent (a : Cover red p) : ∃ r, toCover red p r = a^2 :=
  ⟨_,RootExtension.exponent K _ a⟩

theorem universal_property (v : R →ₐ[K] S) [IsReduced S] :
    (∃! w : Cover red p →ₐ[K] S, w.comp (toCover red p) = v) ↔
      ∃! q, Integrates red (v.comp p) q :=
  (RootExtension.lift_iff _ v).trans
    ((finite_criterion red p v).symm.trans (unique_iff red _).symm)

theorem minimal {v : R →ₐ[K] S} [IsReduced S] (hv : Function.Injective v)
    {w : Cover red p →ₐ[K] S} (hw : w.comp (toCover red p) = v) : Function.Injective w := by
  have : IsReduced R := isReduced_of_injective v hv
  let := RootExtension.reduced K (scalars red p : Set R)
  intro x y e
  obtain ⟨a,ha⟩ := exponent red p x
  obtain ⟨b,hb⟩ := exponent red p y
  apply sq_injective K
  rw [← ha,← hb]
  congr 1
  apply hv
  rw [← hw,AlgHom.comp_apply,AlgHom.comp_apply,ha,hb,map_pow,map_pow,e]

variable [IsReduced R]

theorem reduced : IsReduced (Cover red p) := RootExtension.reduced K _

theorem injective : Function.Injective (toCover red p) :=
  RootExtension.inclusion_injective K _

theorem cover_line : ∃! q, Integrates red ((toCover red p).comp p) q := by
  let := reduced red p
  apply (universal_property red p (toCover red p)).mp
  exact ⟨AlgHom.id K _,rfl,fun _ hw => RootExtension.unique _ hw⟩

theorem trivial_iff :
    Function.Bijective (toCover red p) ↔ ∃! q, Integrates red p q := by
  exact (RootExtension.bijective_iff _ K).trans
    ((finite_criterion red p (AlgHom.id K R)).symm.trans (unique_iff red p).symm)

omit [IsReduced R] in
theorem factors {v : R →ₐ[K] S} [IsReduced S] (hv : Function.Injective v)
    {q : G.Involutions →ₐ[K] S[X]} (hq : Integrates red (v.comp p) q) :
    ∃! w : Cover red p →ₐ[K] S, Function.Injective w ∧ w.comp (toCover red p) = v := by
  obtain ⟨w,hw,hu⟩ := (universal_property red p v).mpr
    ⟨q,hq,fun _ h => ((integrates_iff red _ _).mp h).right ((integrates_iff red _ _).mp hq)⟩
  exact ⟨w,⟨minimal red p hv hw,hw⟩,fun _ h => hu _ h.2⟩

end
end PhaseTwo.LineRing
