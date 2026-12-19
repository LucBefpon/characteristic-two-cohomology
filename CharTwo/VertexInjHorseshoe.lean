import CharTwo.VertexInjExact

/-!
# Injective dimension of an extension

Construct the middle injective resolution explicitly. The cokernel of
the first injection sits in a short exact sequence between the two
outside cokernels, so the construction iterates.
-/

noncomputable section
namespace CharTwo.Vertex.Injective.Short

open Bar
set_option autoImplicit false

variable {R U V W E J U' W' Q : Type} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup E] [Module R E]
  [AddCommGroup J] [Module R J] [AddCommGroup U'] [Module R U']
  [AddCommGroup W'] [Module R W'] [AddCommGroup Q] [Module R Q]
  {i : U →ₗ[R] V} {p : V →ₗ[R] W} (h : Short i p)
  {u : U →ₗ[R] E} {w : W →ₗ[R] J} {a : E →ₗ[R] U'} {b : J →ₗ[R] W'}
  {f : V →ₗ[R] E} {c : E × J →ₗ[R] Q}

include h

theorem prod_mono (hu : Function.Injective u) (hw : Function.Injective w)
    (hf : ∀ x, f (i x) = u x) : Function.Injective (f.prod (w.comp p)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have hp : p y = 0 := hw ((congrArg Prod.snd hy).trans (map_zero w).symm)
  obtain ⟨x,rfl⟩ := h.lift hp
  have hx : u x = 0 := (hf x).symm.trans (congrArg Prod.fst hy)
  rw [hu (hx.trans (map_zero _).symm),map_zero]

theorem split (hu : IsInjectiveModule R U) (hw : IsInjectiveModule R W) :
    IsInjectiveModule R V := by
  obtain ⟨r,hr⟩ := hu i h.mono LinearMap.id
  have he (x : U) : r (i x) = x := LinearMap.congr_fun hr x
  have hm : Function.Bijective (r.prod p) := by
    refine ⟨h.prod_mono (u := LinearMap.id) (w := LinearMap.id) (f := r)
      (fun _ _ h => h) (fun _ _ h => h) he,?_⟩
    rintro ⟨x,z⟩
    obtain ⟨y,rfl⟩ := h.epi z
    refine ⟨i (x-r y)+y,Prod.ext ?_ ?_⟩
    · change r (i (x-r y)+y) = x
      rw [map_add,he,sub_add_cancel]
    change p (i (x-r y)+y) = p y
    rw [map_add,h.zero,zero_add]
  let e := LinearEquiv.ofBijective (r.prod p) hm
  have hp : InjDimLE R 0 (U × W) := by
    rw [InjDimLE]
    exact prod hu hw
  have ht : InjDimLE R 0 V := Injective.equiv (n := 0) e hp
  rw [InjDimLE] at ht
  exact @ht

/-- The row of cokernels in the injective horseshoe. -/
theorem cokernels (hu : Short u a) (hw : Short w b) (hf : ∀ x, f (i x) = u x)
    (hc : Short (f.prod (w.comp p)) c) :
    ∃ (s : U' →ₗ[R] Q) (t : Q →ₗ[R] W'), Short s t := by
  have hc0 (x : U) : c (u x,0) = 0 := by
    have hx := hc.zero (i x)
    change c (f (i x),w (p (i x))) = 0 at hx
    rwa [hf,h.zero,map_zero] at hx
  obtain ⟨s,hs⟩ := hu.factor (c.comp (LinearMap.inl R E J)) hc0
  obtain ⟨t,ht⟩ := hc.factor (b.comp (LinearMap.snd R E J)) (fun y => hw.zero (p y))
  have h1 (e : E) : s (a e) = c (e,0) := hs _
  have h2 (e : E) (j : J) : t (c (e,j)) = b j := ht _
  refine ⟨s,t,?_,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨e,rfl⟩ := hu.epi x
    rw [h1] at hx
    obtain ⟨y,hy⟩ := hc.lift hx
    have hp : p y = 0 := hw.mono ((congrArg Prod.snd hy).trans (map_zero w).symm)
    obtain ⟨x,rfl⟩ := h.lift hp
    have he : u x = e := (hf x).symm.trans (congrArg Prod.fst hy)
    rw [← he,hu.zero]
  · ext z
    rw [LinearMap.mem_range,LinearMap.mem_ker]
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨e,rfl⟩ := hu.epi x
      rw [h1,h2,map_zero]
    obtain ⟨⟨e,j⟩,rfl⟩ := hc.epi z
    rw [h2]
    intro hj
    obtain ⟨z,rfl⟩ := hw.lift hj
    obtain ⟨y,rfl⟩ := h.epi z
    have he : (e-f y,(0:J)) = (e,w (p y)) - (f.prod (w.comp p)) y :=
      Prod.ext rfl (sub_self _).symm
    exact ⟨a (e-f y),by rw [h1,he,map_sub,hc.zero,sub_zero]⟩
  intro z
  obtain ⟨j,rfl⟩ := hw.epi z
  exact ⟨c (0,j),h2 _ _⟩

/-- A common bound on the two outside terms bounds the middle term. -/
theorem middle {n : ℕ} (hu : InjDimLE R n U) (hw : InjDimLE R n W) : InjDimLE R n V := by
  induction n generalizing U V W with
  | zero =>
    rw [InjDimLE] at hu hw ⊢
    exact h.split hu hw
  | succ n ih =>
    obtain ⟨E,U',_,_,_,_,u,a,he,hu,hu'⟩ := resolve_iff.mp hu
    obtain ⟨J,W',_,_,_,_,w,b,hj,hw,hw'⟩ := resolve_iff.mp hw
    obtain ⟨f,hf⟩ := he i h.mono u
    have hf' (x) : f (i x) = u x := LinearMap.congr_fun hf x
    have hc := quotient (h.prod_mono hu.mono hw.mono hf')
    obtain ⟨s,t,ht⟩ := h.cokernels hu hw hf' hc
    exact hc.resolve (prod he hj) (ih ht hu' hw')

end CharTwo.Vertex.Injective.Short
