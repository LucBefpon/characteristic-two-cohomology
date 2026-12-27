import CharTwo.VertexInjHorseshoe

/-!
# Injective dimension of a summand

For a split inclusion of M in B, embed B in an injective V. The
cokernel V/M is a direct summand of the product of V/B and V.
Indeed a lift of the idempotent to V supplies one coordinate and
its difference from the identity supplies the other. This avoids
any assumption of finite generation or of minimal resolutions.
-/

noncomputable section
namespace CharTwo.Vertex.Injective

open Bar
set_option autoImplicit false

variable {R M B V C Q : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup B] [Module R B] [AddCommGroup V] [Module R V]
    [AddCommGroup C] [Module R C] [AddCommGroup Q] [Module R Q]
    {n : ℕ}

theorem bound_of_injective (h : IsInjectiveModule R M) (n : ℕ) : InjDimLE R n M := by
  induction n with
  | zero => rw [InjDimLE];exact h
  | succ _ ih => exact extend_bound ih

theorem prod_bound (h : InjDimLE R n C) (h' : InjDimLE R n V) : InjDimLE R n (C × V) := by
  have hs : Short (LinearMap.inl R C V) (LinearMap.snd R C V) := by
    refine ⟨fun _ _ he => congrArg Prod.fst he,?_,fun v => ⟨(0,v),rfl⟩⟩
    apply SetLike.ext
    rintro ⟨c,v⟩
    rw [LinearMap.mem_range,LinearMap.mem_ker]
    exact ⟨fun ⟨_,he⟩ => (congrArg Prod.snd he).symm,fun he => ⟨c,Prod.ext rfl he.symm⟩⟩
  exact hs.middle h h'

theorem cokernel_retract (i : M →ₗ[R] B) (r : B →ₗ[R] M) (hr : ∀ x, r (i x) = x)
    {j : B →ₗ[R] V} {p : V →ₗ[R] C} {q : V →ₗ[R] Q} (hv : IsInjectiveModule R V)
    (hp : Short j p) (hq : Short (j.comp i) q) :
    ∃ (f : Q →ₗ[R] C × V) (g : C × V →ₗ[R] Q), ∀ x, g (f x) = x := by
  obtain ⟨u,hu⟩ := hv j hp.mono ((j.comp i).comp r)
  have he (x : B) : u (j x) = j (i (r x)) := LinearMap.congr_fun hu x
  obtain ⟨a,ha⟩ := hq.factor p (fun x => hp.zero (i x))
  obtain ⟨b,hb⟩ := hp.factor (q.comp u) (fun x => by
    rw [LinearMap.comp_apply,he]
    exact hq.zero _)
  obtain ⟨t,ht⟩ := hq.factor (LinearMap.id - u) (fun x => by
    rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,he,hr,sub_self])
  refine ⟨a.prod t,b.coprod q,fun x => ?_⟩
  obtain ⟨v,rfl⟩ := hq.epi x
  change b (a (q v)) + q (t (q v)) = q v
  rw [ha,hb,ht,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,map_sub,add_sub_cancel]

theorem retract (h : InjDimLE R n B) (i : M →ₗ[R] B) (r : B →ₗ[R] M)
    (hr : ∀ x, r (i x) = x) : InjDimLE R n M := by
  induction n generalizing M B with
  | zero =>
    rw [InjDimLE] at h ⊢
    exact h.retract i r hr
  | succ n ih =>
    obtain ⟨V,C,_,_,_,_,j,p,hv,hp,hc⟩ := resolve_iff.mp h
    have hi : Function.Injective i := (show Function.LeftInverse r i from hr).injective
    have hq := Short.quotient (i := j.comp i) (hp.mono.comp hi)
    obtain ⟨f,g,hg⟩ := cokernel_retract i r hr hv hp hq
    exact hq.resolve hv (ih (prod_bound hc (bound_of_injective hv n)) f g hg)

end CharTwo.Vertex.Injective
