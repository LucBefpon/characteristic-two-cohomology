import EveAffineUniversal
import EveAffineQuotient

/-!
One comparison over G before every embedding. Express the action test
using only the second presentation's own elements and its descended action.
-/
namespace TargetBridge.OpenProduct
open TopologicalSpace LRS CharTwo CharTwo.OrbitOpen QuotAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K R A Z : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [TopologicalSpace Z] {L : LRS K Z} {G : AffineGroup K A} {j : R →ₐ[K] A}
    {X : G.AlgebraAction R} {J : G.SubgroupEquations} {hc : Covers j (charts j)}

/-- The comparison and its inverse are chosen independently of Y, M and
the immersion. The alternative quotient test contains no reference to a
point of the original upper open or a product arrow from that open. -/
theorem transfer_embedding (m : Homogeneous J (parameter G hc))
    (hj : X.Equivariant G.leftRegular j) {Q : Target K}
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
      ∀ {Y D : Type} [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
        (b : Binary P (Spec K A) M) (a : Hom M P) (e : Hom L P), e.IsOpenImmersion →
        (e.comp u).IsOpenImmersion ∧ (e.comp u).comp π = e.comp q ∧
        (Equivariant X b a (e.comp u) ↔
          ∀ {S : Type} [CommRing S] [Algebra K S] (x : Q.obj S) (g : G.Point S),
          a.comp (b.pair (e.comp (E S x)) (Spec.map g.eval)) = e.comp (E S (n.act g⁻¹ x))) := by
  intro W π q
  obtain ⟨n,u,base,unique,⟨v,bv,vu,uv⟩,act⟩ :=
    openSpec.compare_quotient m σ inv univ hL E nat
  have onto {S : Type} [CommRing S] [Algebra K S] (x : Q.obj S) :
      ∃ p : Test K (charts j) S, u.comp (asMap p) = E S x := by
    obtain ⟨p,hp⟩ := asMap_bijective.2 (v.comp (E S x))
    exact ⟨p,(congrArg (Hom.comp u) hp).trans (congrArg (fun t => Hom.comp t (E S x)) uv)⟩
  refine ⟨n,u,base,unique,⟨v,bv,vu,uv⟩,?_⟩
  intro Y D _ _ P M b a e he
  refine ⟨he.comp (Hom.open_of_inverse vu uv),congrArg (Hom.comp e) base,?_⟩
  rw [target_test_iff m hj]
  constructor
  · intro h S _ _ x g
    obtain ⟨p,hp⟩ := onto x
    have r := h p g
    change a.comp (b.pair (e.comp (u.comp (asMap p))) (Spec.map g.eval)) =
      e.comp (u.comp (asMap (m.act g⁻¹ p))) at r
    rw [act,hp,Equiv.symm_apply_apply] at r
    exact r
  intro h S _ _ p g
  change a.comp (b.pair (e.comp (u.comp (asMap p))) (Spec.map g.eval)) =
    e.comp (u.comp (asMap (m.act g⁻¹ p)))
  rw [act]
  have r := h ((E S).symm (u.comp (asMap p))) g
  rw [Equiv.apply_symm_apply] at r
  exact r

#check @transfer_embedding
#print axioms transfer_embedding
#print axioms TargetBridge.openSpec.fromAffines
#print axioms fromPairs
#print axioms comparison_spec
#print axioms target_test_iff
#print axioms TargetBridge.Equivariant.tests_iff
#print axioms universal
#print axioms comparison_open_iff
#print axioms TargetBridge.openSpec.compare_quotient

end
end TargetBridge.OpenProduct
