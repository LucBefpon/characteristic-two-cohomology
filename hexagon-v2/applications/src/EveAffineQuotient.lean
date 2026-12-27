import EveAffineBased
import QuotAtlasUniqueness

/-!
For a homogeneous quotient, preserving the base determines the whole
comparison, not just its value at the marked point. A presentation that
represents any other universal quotient of the same subgroup gives a
based isomorphism without a preselected comparison between the two models.
-/
namespace TargetBridge.openSpec
open TopologicalSpace LRS CharTwo CharTwo.OrbitOpen QuotAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000

variable {K R A Z : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [TopologicalSpace Z] {L : LRS K Z} {G : AffineGroup K A} {j : R →ₐ[K] A}
    {J : G.SubgroupEquations} {hc : Covers j (charts j)}

/-- Transport a based arrow back to a natural endomorphism of the original
represented quotient. Quotient uniqueness forces this endomorphism to be
the identity. No descent property of an arbitrary receiving LRS is used. -/
theorem based_forced (m : Homogeneous J (parameter G hc))
    (F : ∀ (S : Type) [CommRing S] [Algebra K S], Test K (charts j) S ≃ Hom (Spec K S) L)
    (hn : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (p : Test K (charts j) S) (v : S →ₐ[K] T),
        F T (push v p) = (F S p).comp (Spec.map v))
    (u : Hom (openSpec K (zariski (charts j))) L)
    (h : u.comp (asMap (⟨j,hc⟩ : Test K (charts j) A)) = F A ⟨j,hc⟩)
    {S : Type} [CommRing S] [Algebra K S] (p : Test K (charts j) S) :
    u.comp (asMap p) = F S p := by
  let W := represented K (charts j)
  let f : Morphism W W := {
    app := fun {T} _ _ x => (F T).symm (u.comp (asMap x))
    nat := by
      intro T B _ _ _ _ v x
      apply (F B).injective
      change F B (push v ((F T).symm (u.comp (asMap x)))) =
        F B ((F B).symm (u.comp (asMap (push v x))))
      rw [hn,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact congrArg (Hom.comp u) (asMap_push x v) }
  have app {T : Type} [CommRing T] [Algebra K T] (x : Test K (charts j) T) :
      F T (f.app x) = u.comp (asMap x) := (F T).apply_symm_apply _
  have hf : f.comp (parameter G hc) = parameter G hc := by
    apply Morphism.ext
    intro T _ _ x
    apply (F T).injective
    refine (app ((parameter G hc).app x)).trans ?_
    let p₀ : Test K (charts j) A := ⟨j,hc⟩
    change u.comp (asMap (push x.eval p₀)) = F T (push x.eval p₀)
    rw [←asMap_push,hn]
    exact congrArg (fun t => Hom.comp t (Spec.map x.eval)) h
  have e : f = idTest W := (m.quotient m.invariant).unique hf rfl
  have ep : f.app p = p := congrArg (fun a : Morphism W W => a.app p) e
  exact (app p).symm.trans (congrArg (F S) ep)

/-- Start with the universal property of the alternate quotient Q and a
charted L representing Q on affine tests. The resulting map from the upper
open to L is unique *solely* over G. It has an actual inverse over G and
intertwines the two descended actions on every test algebra. -/
theorem compare_quotient (m : Homogeneous J (parameter G hc)) {Q : Target K}
    (σ : Morphism (groupFunctor G) Q) (inv : Invariant J σ)
    (univ : ∀ (T : Target K) (a : Morphism (groupFunctor G) T), Invariant J a →
      ∃! k : Morphism Q T, k.comp σ = a)
    (hL : HasCharts L)
    (E : ∀ (S : Type) [CommRing S] [Algebra K S], Q.obj S ≃ Hom (Spec K S) L)
    (nat : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (x : Q.obj S) (v : S →ₐ[K] T), E T (Q.map v x) = (E S x).comp (Spec.map v)) :
    let W := openSpec K (zariski (charts j))
    let π := asMap (⟨j,hc⟩ : Test K (charts j) A)
    let q := E A (σ.app G.generic)
    ∃ (n : Homogeneous J σ) (u : Hom W L), u.comp π = q ∧
      (∀ k : Hom W L, k.comp π = q → k = u) ∧
      (∃ v : Hom L W, v.comp q = π ∧ v.comp u = Hom.ident W ∧ u.comp v = Hom.ident L) ∧
      ∀ {S : Type} [CommRing S] [Algebra K S] (p : Test K (charts j) S) (a : G.Point S),
        u.comp (asMap (m.act a p)) = E S (n.act a ((E S).symm (u.comp (asMap p)))) := by
  intro W π q
  obtain ⟨n,g,⟨_,f,hf,fg,gf⟩,_⟩ := compare_alternate m σ inv univ
  let e (S : Type) [CommRing S] [Algebra K S] : Test K (charts j) S ≃ Q.obj S := {
    toFun := f.app
    invFun := g.app
    left_inv := fun x => congrArg
      (fun a : Morphism (represented K (charts j)) (represented K (charts j)) => a.app x) gf
    right_inv := fun x => congrArg (fun a : Morphism Q Q => a.app x) fg }
  let F (S : Type) [CommRing S] [Algebra K S] := (e S).trans (E S)
  have hn {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (p : Test K (charts j) S) (v : S →ₐ[K] T) :
      F T (push v p) = (F S p).comp (Spec.map v) :=
    (congrArg (E T) (f.nat v p).symm).trans (nat (f.app p) v)
  have hq : F A ⟨j,hc⟩ = q := congrArg (E A) (compared hf G.generic)
  obtain ⟨u,⟨hu,base,back⟩,_⟩ := basedIsoOfTests hL F hn ⟨j,hc⟩ q hq
  refine ⟨n,u,base,?_,back,?_⟩
  · intro k hk
    apply (openSpec.hasCharts K _).hom_ext
    intro S _ _ t
    obtain ⟨p,rfl⟩ := asMap_bijective.2 t
    exact (based_forced m F hn k (hk.trans hq.symm) p).trans (hu p).symm
  intro S _ _ p a
  rw [hu,hu]
  change E S (f.app (m.act a p)) = E S (n.act a ((E S).symm (E S (f.app p))))
  rw [Equiv.symm_apply_apply,n.act_compared m hf]

#print axioms based_forced
#print axioms compare_quotient

end
end TargetBridge.openSpec
