import CharTwo.VertexInjRetract
import Mathlib.LinearAlgebra.LinearPMap

/-!
# Baer's criterion for the extension property

The injectivity predicate used in the ring conclusions is equivalent to
testing the extension property on all ideals. Extend a partial map to
one more cyclic summand by testing the colon ideal. Then use a maximal
partial extension.
-/

noncomputable section
namespace CharTwo.Vertex.Injective
set_option autoImplicit false
open Bar

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

def Baer (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (I : Ideal R) (f : I →ₗ[R] M), ∃ y : M, ∀ a : I, f a = a.val • y

theorem Baer.extend_one (h : Baer R M) (u : N →ₗ.[R] M) (x : N) :
    ∃ w : N →ₗ.[R] M, u ≤ w ∧ x ∈ w.domain := by
  let f := LinearMap.toSpanSingleton R N x
  let I : Ideal R := u.domain.comap f
  let i : I →ₗ[R] u.domain := f.restrict fun _ hx => hx
  obtain ⟨y,hy⟩ := h I (u.toFun.comp i)
  have h0 (c : R) (hc : c • x = 0) : (RingHom.id R) c • y = 0 := by
    have hm : c ∈ I := by
      change c • x ∈ u.domain
      rw [hc]
      exact Submodule.zero_mem _
    change c • y = 0
    have he := hy ⟨c,hm⟩
    rw [LinearMap.comp_apply,show i ⟨c,hm⟩ = 0 from Subtype.ext hc,map_zero] at he
    exact he.symm
  let v : N →ₗ.[R] M := LinearPMap.mkSpanSingleton' x y h0
  have agree (a : u.domain) (b : v.domain) (e : a.val = b.val) : u a = v b := by
    obtain ⟨b,hb⟩ := b
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp
      (show b ∈ Submodule.span R {x} from hb)
    change a.val = c • x at e
    have hm : c ∈ I := show c • x ∈ u.domain from e ▸ a.property
    rw [show a = i ⟨c,hm⟩ from Subtype.ext e]
    exact (hy ⟨c,hm⟩).trans (LinearPMap.mkSpanSingleton'_apply x y h0 c hb).symm
  refine ⟨u.sup v agree,u.left_le_sup v agree,?_⟩
  rw [LinearPMap.domain_sup]
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))

theorem Baer.extend_partial (h : Baer R M) (u : N →ₗ.[R] M) :
    ∃ w : N →ₗ[R] M, ∀ a : u.domain, w a.val = u a := by
  have upper (c : Set (N →ₗ.[R] M)) (_ : c ⊆ Set.univ) (hc : IsChain (· ≤ ·) c) :
      ∀ y ∈ c, ∃ z ∈ (Set.univ : Set (N →ₗ.[R] M)), ∀ x ∈ c, x ≤ z :=
    fun _ _ => ⟨LinearPMap.sSup c hc.directedOn,Set.mem_univ _,fun _ hx =>
      LinearPMap.le_sSup hc.directedOn hx⟩
  obtain ⟨v,hu,hv⟩ := zorn_le_nonempty₀ Set.univ upper u (Set.mem_univ _)
  have ht (x : N) : x ∈ v.domain := by
    obtain ⟨w,hw,hx⟩ := h.extend_one v x
    exact (hv.2 (Set.mem_univ _) hw).1 hx
  let i : N →ₗ[R] v.domain := LinearMap.codRestrict v.domain LinearMap.id ht
  exact ⟨v.toFun.comp i,fun a => (hu.2 (x := a) (y := i a.val) rfl).symm⟩

theorem baer_iff : Baer R M ↔ IsInjectiveModule R M := by
  constructor
  · intro h U W _ _ _ _ j hj f
    let e := LinearEquiv.ofInjective j hj
    let u : W →ₗ.[R] M := ⟨j.range,f.comp e.symm.toLinearMap⟩
    obtain ⟨w,hw⟩ := h.extend_partial u
    refine ⟨w,LinearMap.ext fun x => ?_⟩
    exact (hw (e x)).trans (congrArg f (e.symm_apply_apply x))
  intro h I f
  obtain ⟨g,hg⟩ := h I.subtype Subtype.val_injective f
  exact ⟨g 1,fun a => by rw [←hg,LinearMap.comp_apply,Submodule.subtype_apply,←map_smul,
    smul_eq_mul,mul_one]⟩

end CharTwo.Vertex.Injective
