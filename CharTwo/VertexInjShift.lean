import CharTwo.VertexInjRetract

/-!
# Independence of the injective dimension bound from a chosen embedding

For two embeddings of the same module into injectives, the first
cokernel is a summand of the second cokernel plus the first injective.
Thus the successor formula can be applied to any chosen embedding.
-/

noncomputable section
namespace CharTwo.Vertex.Injective.Short
set_option autoImplicit false
open Bar

variable {R U E V W C : Type} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup E] [Module R E] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [AddCommGroup C] [Module R C]
    {i : U →ₗ[R] E} {p : E →ₗ[R] W} {j : U →ₗ[R] V} {q : V →ₗ[R] C}
    (hi : Short i p) (he : IsInjectiveModule R E) {n : ℕ}

include hi he

theorem compare_cokernels (hj : Short j q) (hv : IsInjectiveModule R V) :
    ∃ (f : W →ₗ[R] C × E) (g : C × E →ₗ[R] W), ∀ x, g (f x) = x := by
  obtain ⟨a,ha⟩ := hv i hi.mono j
  obtain ⟨b,hb⟩ := he j hj.mono i
  have ea (x : U) : a (i x) = j x := LinearMap.congr_fun ha x
  have eb (x : U) : b (j x) = i x := LinearMap.congr_fun hb x
  obtain ⟨c,hc⟩ := hi.factor (q.comp a) (fun x => by rw [LinearMap.comp_apply,ea,hj.zero])
  obtain ⟨d,hd⟩ := hj.factor (p.comp b) (fun x => by rw [LinearMap.comp_apply,eb,hi.zero])
  obtain ⟨t,ht⟩ := hi.factor (LinearMap.id - b.comp a) (fun x => by
    rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,ea,eb,sub_self])
  refine ⟨c.prod t,d.coprod p,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := hi.epi x
  change d (c (p z)) + p (t (p z)) = p z
  rw [hc,LinearMap.comp_apply,hd,ht,LinearMap.comp_apply,LinearMap.sub_apply,
    LinearMap.comp_apply,LinearMap.id_apply,map_sub,add_sub_cancel]

theorem shift (h : InjDimLE R (n+1) U) : InjDimLE R n W := by
  obtain ⟨V,C,_,_,_,_,j,q,hv,hj,hc⟩ := resolve_iff.mp h
  obtain ⟨f,g,hg⟩ := hi.compare_cokernels he hj hv
  exact retract (prod_bound hc (bound_of_injective he n)) f g hg

theorem shift_iff : InjDimLE R (n+1) U ↔ InjDimLE R n W := ⟨hi.shift he,hi.resolve he⟩

end CharTwo.Vertex.Injective.Short
