import PhaseTwo.RepDLocalClear
import PhaseTwo.RepDOpenPair

/-!
# Matching principal affine neighbourhoods

The images of the two localizations agree inside a common principal
localization of the ambient domain. This gives an algebra equivalence
compatible with all geometric and infinitesimal tests.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
open _root_.PhaseTwo.Chart CharTwo.OrbitOpen
open CharTwo.AffineGroup.AlgebraAction

variable {G : AffineGroup K A} {X : G.AlgebraAction B} {x : B →ₐ[K] K}
    {Y : G.AlgebraAction C} {y : C →ₐ[K] K}

variable {i : B →ₐ[K] A} {j : C →ₐ[K] A} {p s : B} {q t : C}

def MatchedOpens (i : B →ₐ[K] A) (j : C →ₐ[K] A) (s : B) (t : C) : Prop :=
  ∃ e : Localization.Away s ≃ₐ[K] Localization.Away t,
    ∀ (D : Type) [CommRing D] [Algebra K D] (u : A →ₐ[K] D),
      (IsUnit ((u.comp i) s) ↔ IsUnit ((u.comp j) t)) ∧
      ∀ (hs : IsUnit ((u.comp i) s)) (ht : IsUnit ((u.comp j) t)),
        (awayLiftAlgHom (u.comp j) ht).comp e.toAlgHom = awayLiftAlgHom (u.comp i) hs

theorem range_equiv {f : B →ₐ[K] R} {g : C →ₐ[K] R}
    (hf : Function.Injective f) (hg : Function.Injective g) (he : f.range = g.range) :
    ∃ e : B ≃ₐ[K] C, g.comp e.toAlgHom = f := by
  let l := AlgEquiv.ofInjective f hf
  let r := AlgEquiv.ofInjective g hg
  let u := Subalgebra.equivOfEq _ _ he
  refine ⟨l.trans (u.trans r.symm),?_⟩
  apply AlgHom.ext
  intro b
  exact congrArg Subtype.val (r.apply_symm_apply (u (l b)))

theorem matched_push {d : A} {u : A →ₐ[K] R} (hu : IsUnit (u d))
    (hs : IsUnit (((loc K d).comp i) s)) (hv : IsUnit ((u.comp i) s)) :
    (awayLiftAlgHom u hu).comp (awayLiftAlgHom ((loc K d).comp i) hs) =
      awayLiftAlgHom (u.comp i) hv := by
  apply loc_ext
  rw [AlgHom.comp_assoc,loc_eval,loc_eval,← AlgHom.comp_assoc,loc_eval]

theorem matched_of_clear [IsDomain A] (hi : Function.Injective i) (hj : Function.Injective j)
    (hd : i p * j q ≠ 0) (hp : ∀ c, j c ∈ clearedDomain i p)
    (hq : ∀ b, i b ∈ clearedDomain j q)
    (hs : CommonDenom i j p q s) (ht : CommonDenom j i q p t) :
    MatchedOpens i j s t := by
  let d := i p * j q
  let l := loc K d
  have h₁ : Function.Injective l := OrbitOpen.away_injective hd
  have hu : IsUnit ((l.comp i) s) := (hs.test l).mpr (loc_unit K d)
  have hv : IsUnit ((l.comp j) t) :=
    (ht.test l).mpr (by rw [mul_comm]; exact loc_unit K d)
  have he := le_antisymm (overlap_le hq ht hs l hv hu) (overlap_le hp hs ht l hu hv)
  obtain ⟨e,he⟩ := range_equiv (Rep.away_injective (p := l.comp i) (s := s) (h₁.comp hi) hu)
    (Rep.away_injective (p := l.comp j) (s := t) (h₁.comp hj) hv) he
  refine ⟨e,?_⟩
  intro D _ _ u
  constructor
  · rw [AlgHom.comp_apply,AlgHom.comp_apply,hs.test,ht.test,mul_comm]
  intro h₁' h₂'
  have hd' : IsUnit (u d) := (hs.test u).mp h₁'
  rw [← matched_push hd' hv h₂',← matched_push hd' hu h₁',AlgHom.comp_assoc,he]

theorem cleared_mono (h : p ∣ s) : clearedDomain i p ≤ clearedDomain i s := by
  obtain ⟨a,rfl⟩ := h
  rintro x ⟨n,b,hb⟩
  refine ⟨n,b*a^n,?_⟩
  rw [map_mul,mul_pow,← mul_assoc,hb,map_mul,map_pow]

end PhaseTwo.Rep
