import CharTwo.VertexLocalizedExact
import Mathlib.RingTheory.Spectrum.Maximal.Localization

/-!
# The self-injective dimension bound at every localization

Every localization of a noetherian ring of finite self-injective
dimension is noetherian with the same upper bound. In particular this
verifies the local Gorenstein condition at all primes.
-/

noncomputable section
namespace CharTwo
set_option autoImplicit false
open Bar Vertex.Injective

variable {R T M X : Type} [CommRing R] [CommRing T] [Algebra R T] (S : Submonoid R)
    [IsLocalization S T] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module R X] [Module T X] [IsScalarTower R T X] {n : ℕ}

theorem InjDimLE.localization [IsNoetherianRing R] (h : InjDimLE R n M)
    (f : M →ₗ[R] X) [IsLocalizedModule S f] : InjDimLE T n X := by
  induction n generalizing M X with
  | zero =>
    rw [InjDimLE] at h ⊢
    exact localized_injective S f h
  | succ n ih =>
    obtain ⟨V,W,_,_,_,_,i,p,hv,hp,hw⟩ := resolve_iff.mp h
    let _ : Module T (LocalizedModule S V) := LocalizedModule.moduleOfIsLocalization
    let _ : Module T (LocalizedModule S W) := LocalizedModule.moduleOfIsLocalization
    let _ : IsScalarTower R T (LocalizedModule S V) := LocalizedModule.instIsScalarTower T
    let _ : IsScalarTower R T (LocalizedModule S W) := LocalizedModule.instIsScalarTower T
    let g := LocalizedModule.mkLinearMap S V
    let l := LocalizedModule.mkLinearMap S W
    have he := hp.localized (T := T) S f g l
    exact he.resolve (localized_injective S g hv) (ih hw l)

include S in
theorem InjDimLE.localize_self [IsNoetherianRing R] (h : InjDimLE R n R) :
    InjDimLE T n T := h.localization S (Algebra.linearMap R T)

include S in
theorem Gorenstein.localization (h : Gorenstein R) : Gorenstein T := by
  obtain ⟨hR,n,hn⟩ := h
  let := hR
  refine ⟨(isNoetherianRing_iff_ideal_fg _).mpr ?_,n,hn.localize_self S⟩
  intro I
  rw [←IsLocalization.map_under S T I]
  exact Ideal.FG.map (IsNoetherian.noetherian _) _

theorem Gorenstein.atPrime (h : Gorenstein R) (P : Ideal R) [P.IsPrime] :
    Gorenstein (Localization.AtPrime P) := h.localization P.primeCompl

theorem Gorenstein.uniform (h : Gorenstein R) :
    ∃ n : ℕ, ∀ (P : Ideal R) [P.IsPrime],
      InjDimLE (Localization.AtPrime P) n (Localization.AtPrime P) := by
  obtain ⟨hR,n,hn⟩ := h
  let := hR
  exact ⟨n,fun P _ => hn.localize_self P.primeCompl⟩

end CharTwo
