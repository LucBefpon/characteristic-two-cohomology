import CharTwo.VertexInjHorseshoe

/-!
# Dimension shifting for kernels

For a surjection between modules of injective dimension at most n,
the kernel has injective dimension at most n+1.
-/

noncomputable section
namespace CharTwo.Vertex.Injective.Short

open Bar
set_option autoImplicit false

variable {R U V W E V' Q : Type} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup E] [Module R E]
  [AddCommGroup V'] [Module R V'] [AddCommGroup Q] [Module R Q]
  {i : U →ₗ[R] V} {p : V →ₗ[R] W} (h : Short i p)
  {j : V →ₗ[R] E} {a : E →ₗ[R] V'} {c : E →ₗ[R] Q}

include h

theorem subquotient (hv : Short j a) (hc : Short (j.comp i) c) :
    ∃ (s : W →ₗ[R] Q) (t : Q →ₗ[R] V'), Short s t := by
  obtain ⟨s,hs⟩ := h.factor (c.comp j) hc.zero
  obtain ⟨t,ht⟩ := hc.factor a (fun x => hv.zero (i x))
  have h1 (y : V) : s (p y) = c (j y) := hs _
  refine ⟨s,t,?_,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨y,rfl⟩ := h.epi z
    rw [h1] at hz
    obtain ⟨x,hx⟩ := hc.lift hz
    have he : i x = y := hv.mono hx
    rw [← he,h.zero]
  · ext z
    rw [LinearMap.mem_range,LinearMap.mem_ker]
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨y,rfl⟩ := h.epi w
      rw [h1,ht,hv.zero]
    obtain ⟨e,rfl⟩ := hc.epi z
    rw [ht]
    intro he
    obtain ⟨y,rfl⟩ := hv.lift he
    exact ⟨p y,h1 _⟩
  intro z
  obtain ⟨e,rfl⟩ := hv.epi z
  exact ⟨c e,ht e⟩

theorem kernel {n : ℕ} (hv : InjDimLE R n V) (hw : InjDimLE R n W) : InjDimLE R (n+1) U := by
  cases n with
  | zero =>
    rw [InjDimLE] at hv
    exact h.resolve hv hw
  | succ n =>
    obtain ⟨E,V',_,_,_,_,j,a,he,hv,hv'⟩ := resolve_iff.mp hv
    have hc := quotient (i := j.comp i) (hv.mono.comp h.mono)
    obtain ⟨s,t,ht⟩ := h.subquotient hv hc
    exact hc.resolve he (ht.middle hw (extend_bound hv'))

end CharTwo.Vertex.Injective.Short
