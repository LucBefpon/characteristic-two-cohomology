import CharTwo.VertexGorensteinLocal

/-!
# Detecting injectivity on localizations at maximal ideals

The obstruction to solving a Baer extension problem is measured by
the ideal of scalars for which a solution exists after scaling the map.
A solution after localization puts a denominator in this ideal.
-/

noncomputable section
namespace CharTwo.Vertex.Injective
set_option autoImplicit false
open Bar

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Ideal R} (f : I →ₗ[R] M)

def multipliers : Ideal R where
  carrier := {r | ∃ y : M, ∀ a : I, r • f a = a.val • y}
  zero_mem' := ⟨0,fun a => by rw [zero_smul,smul_zero]⟩
  add_mem' := by
    rintro r s ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,fun a => by rw [add_smul,hx,hy,smul_add]⟩
  smul_mem' := by
    rintro c r ⟨x,hx⟩
    exact ⟨c • x,fun a => by rw [smul_eq_mul,mul_smul,hx,smul_comm]⟩

variable (S : Submonoid R)

theorem local_solution (h : IsInjectiveModule (Localization S) (LocalizedModule S M)) :
    ∃ y : LocalizedModule S M, ∀ a : I, LocalizedModule.mkLinearMap S M (f a) = a.val • y := by
  let i := LocalizedModule.map S I.subtype
  obtain ⟨g,hg⟩ := h i (LocalizedModule.map_injective S _ Subtype.val_injective)
    (LocalizedModule.map S f)
  let l := LocalizedModule.mkLinearMap S R
  refine ⟨g (l 1),fun a => ?_⟩
  have he := LinearMap.congr_fun hg (LocalizedModule.mk a 1)
  rw [LinearMap.comp_apply,show i = _ from rfl,LocalizedModule.map_mk,LocalizedModule.map_mk] at he
  have ha : a.val • l 1 = l a.val := by rw [←map_smul,smul_eq_mul,mul_one]
  have hx := congrArg g ha
  exact he.symm.trans (hx.symm.trans (map_smul (g.restrictScalars R) a.val (l 1)))

theorem denominator [IsNoetherianRing R]
    (h : IsInjectiveModule (Localization S) (LocalizedModule S M)) :
    ∃ s : S, s.val ∈ multipliers f := by
  let l := LocalizedModule.mkLinearMap S M
  obtain ⟨y,hy⟩ := local_solution f S h
  obtain ⟨⟨x,t⟩,ht⟩ := IsLocalizedModule.surj S l y
  change t.val • y = l x at ht
  let F : I →ₗ[R] M := t.val • f - (LinearMap.toSpanSingleton R M x).comp I.subtype
  have hf (a : I) (_ : a ∈ (⊤ : Submodule R I)) : ∃ s : S, s.val • F a ∈ (⊥ : Submodule R M) := by
    have h0 : l (F a) = 0 := by
      change l (t.val • f a - a.val • x) = 0
      rw [map_sub,map_smul,map_smul,←ht,show l (f a) = _ from hy a,smul_comm,sub_self]
    obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff S l).mp h0
    exact ⟨s,hs⟩
  have hI := (Submodule.fg_top I).mpr (IsNoetherian.noetherian I)
  obtain ⟨s,hs⟩ := common_multiple S _ hI F ⊥ hf
  refine ⟨s*t,s.val • x,fun a => ?_⟩
  have he : s.val • (t.val • f a - a.val • x) = 0 := hs a Submodule.mem_top
  rw [smul_sub,sub_eq_zero] at he
  rw [Submonoid.coe_mul,mul_smul,he,smul_comm]

theorem injective_of_local [IsNoetherianRing R]
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      IsInjectiveModule (Localization.AtPrime P) (LocalizedModule P.primeCompl M)) :
    IsInjectiveModule R M := by
  apply baer_iff.mp
  intro J g
  have ht : multipliers g = ⊤ := by
    by_contra hn
    obtain ⟨P,hP,hj⟩ := Ideal.exists_le_maximal _ hn
    let := hP
    obtain ⟨s,hs⟩ := denominator g P.primeCompl (h P)
    exact s.property (hj hs)
  have hu : (1 : R) ∈ multipliers g := by rw [ht];exact Submodule.mem_top
  obtain ⟨y,hy⟩ := hu
  exact ⟨y,fun a => (one_smul R (g a)).symm.trans (hy a)⟩

end CharTwo.Vertex.Injective
