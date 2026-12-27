import EveAffineTests
import TargetBridgeRectangleIso

/-!
A separately charted presentation with a natural identification of all
tests gives inverse *arrows*. Preserve the specified base map and transport
an existing immersion, including the equivariance square.
-/
namespace TargetBridge
open TopologicalSpace LRS CharTwo CharTwo.OrbitOpen QuotAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K Z Y D : Type} [Field K] [TopologicalSpace Z] [TopologicalSpace Y]
    [TopologicalSpace D] {L : LRS K Z} {P : LRS K Y} {M : LRS K D}

theorem LRS.Hom.IsOpenImmersion.comp {u : Hom L P} {e : Hom P M}
    (he : e.IsOpenImmersion) (hu : u.IsOpenImmersion) : (e.comp u).IsOpenImmersion :=
  ⟨he.emb.comp hu.emb,fun z => (hu.iso z).comp (he.iso _)⟩

theorem LRS.Hom.open_of_inverse {u : Hom L P} {v : Hom P L}
    (h : v.comp u = Hom.ident L) (k : u.comp v = Hom.ident P) :
    u.IsOpenImmersion := by
  have l (z : Z) : v.pt (u.pt z) = z := congrArg (fun t => Hom.pt t z) h
  have r (y : Y) : u.pt (v.pt y) = y := congrArg (fun t => Hom.pt t y) k
  let e : Z ≃ₜ Y := {
    toFun := u.pt
    invFun := v.pt
    left_inv := l
    right_inv := r
    continuous_toFun := u.cont
    continuous_invFun := v.cont }
  refine ⟨e.isOpenEmbedding,fun z => ⟨?_,?_⟩⟩
  · have a := Hom.injective_of_comp k (u.pt z) Function.injective_id
    exact l z ▸ a
  · have a : Function.Surjective ((v.comp u).map z) := by
      rw [h]
      exact Function.surjective_id
    intro t
    obtain ⟨s,hs⟩ := a t
    exact ⟨v.map (u.pt z) s,hs⟩

variable {R A : Type} [CommRing R] [Algebra K R] [CommRing A] [Algebra K A] {U : Set R}

/-- Uniqueness is for the arrow realizing the given identification of
tests. Both inverse identities and both equations over the base are actual
equalities of locally ringed maps. -/
theorem openSpec.basedIsoOfTests (hL : HasCharts L)
    (F : ∀ (S : Type) [CommRing S] [Algebra K S], Test K U S ≃ Hom (Spec K S) L)
    (hn : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (p : Test K U S) (v : S →ₐ[K] T),
        F T (push v p) = (F S p).comp (Spec.map v))
    (p₀ : Test K U A) (q : Hom (Spec K A) L) (hq : F A p₀ = q) :
    ∃! u : Hom (openSpec K (zariski U)) L,
      (∀ {S : Type} [CommRing S] [Algebra K S] (p : Test K U S), u.comp (asMap p) = F S p) ∧
      u.comp (asMap p₀) = q ∧
      ∃ v : Hom L (openSpec K (zariski U)), v.comp q = asMap p₀ ∧
        v.comp u = Hom.ident (openSpec K (zariski U)) ∧ u.comp v = Hom.ident L := by
  obtain ⟨u,hu,unique⟩ := openSpec.fromTests (fun S _ _ p => F S p) hn
  let H (S : Type) [CommRing S] [Algebra K S] (t : Hom (Spec K S) L) :=
    asMap ((F S).symm t)
  have nat {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (t : Hom (Spec K S) L) (w : S →ₐ[K] T) :
      H T (t.comp (Spec.map w)) = (H S t).comp (Spec.map w) := by
    unfold H
    rw [asMap_push]
    apply congrArg asMap
    apply (F T).injective
    rw [Equiv.apply_symm_apply,hn,Equiv.apply_symm_apply]
  obtain ⟨v,hv,_⟩ := hL.fromAlgebras H nat
  have back {S : Type} [CommRing S] [Algebra K S] (p : Test K U S) :
      v.comp (F S p) = asMap p :=
    (hv _).trans (congrArg asMap ((F S).symm_apply_apply p))
  refine ⟨u,⟨hu,(hu p₀).trans hq,v,?_,?_,?_⟩,fun k hk => unique k hk.1⟩
  · exact (congrArg (Hom.comp v) hq.symm).trans (back p₀)
  · apply (openSpec.hasCharts K _).hom_ext
    intro S _ _ t
    obtain ⟨p,rfl⟩ := asMap_bijective.2 t
    exact (congrArg (Hom.comp v) (hu p)).trans (back p)
  · apply hL.hom_ext
    intro S _ _ t
    exact (congrArg (Hom.comp u) (hv t)).trans
      ((hu ((F S).symm t)).trans ((F S).apply_symm_apply t))

variable {G : AffineGroup K A} {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    {J : G.SubgroupEquations} {hc : Covers j (charts j)}
    {b : Binary P (Spec K A) M} {a : Hom M P}

/-- Compose the based comparison with the *given* immersion e. The
affine equations are expressed directly in its original parametrization. -/
theorem OpenProduct.based_embedding (m : Homogeneous J (parameter G hc))
    (hj : X.Equivariant G.leftRegular j) (hL : HasCharts L)
    (F : ∀ (S : Type) [CommRing S] [Algebra K S], Test K (charts j) S ≃ Hom (Spec K S) L)
    (hn : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (p : Test K (charts j) S) (v : S →ₐ[K] T),
        F T (push v p) = (F S p).comp (Spec.map v))
    (q : Hom (Spec K A) L) (hq : F A ⟨j,hc⟩ = q)
    (e : Hom L P) (he : e.IsOpenImmersion)
    (ht : ∀ {S : Type} [CommRing S] [Algebra K S] (p : Test K (charts j) S) (g : G.Point S),
      a.comp (b.pair (e.comp (F S p)) (Spec.map g.eval)) = e.comp (F S (m.act g⁻¹ p))) :
    ∃! i : Hom (openSpec K (zariski (charts j))) P,
      (∀ {S : Type} [CommRing S] [Algebra K S] (p : Test K (charts j) S),
        i.comp (asMap p) = e.comp (F S p)) ∧
      i.comp (asMap (⟨j,hc⟩ : Test K (charts j) A)) = e.comp q ∧
      i.IsOpenImmersion ∧ Equivariant X b a i := by
  obtain ⟨u,⟨hu,base,v,_,vu,uv⟩,_⟩ :=
    openSpec.basedIsoOfTests hL F hn ⟨j,hc⟩ q hq
  let i := e.comp u
  have hi {S : Type} [CommRing S] [Algebra K S] (p : Test K (charts j) S) :
      i.comp (asMap p) = e.comp (F S p) := congrArg (Hom.comp e) (hu p)
  refine ⟨i,⟨fun p => hi p,congrArg (Hom.comp e) base,
    he.comp (Hom.open_of_inverse vu uv),?_⟩,?_⟩
  · apply (target_test_iff m hj).mpr
    intro S _ _ p g
    rw [hi,hi]
    exact ht p g
  intro k hk
  apply (openSpec.hasCharts K _).hom_ext
  intro S _ _ t
  obtain ⟨p,rfl⟩ := asMap_bijective.2 t
  exact (hk.1 p).trans (hi p).symm

#print axioms LRS.Hom.open_of_inverse
#print axioms openSpec.basedIsoOfTests
#print axioms OpenProduct.based_embedding

end
end TargetBridge
