import QuotAtlasTensor

/-! The generic pair of group elements detects natural functions on
the product, by faithful descent. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K R A S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {j : R →ₐ[K] A} {U : Set R}
    {J : G.SubgroupEquations} {hc : Covers j (charts j)}

def genericPair (G : AffineGroup K A) (h : Covers j U) :
    Test K (overGroup G U) (A ⊗[K] A) :=
  ⟨Algebra.TensorProduct.map j (AlgHom.id K A), (prod_cover _).mpr (by
    rw [map_comp_includeLeft]
    exact h.comp _)⟩

theorem pair_val (G : AffineGroup K A) (h : Covers j U) :
    (genericPair G h).val = Algebra.TensorProduct.map j (AlgHom.id K A) := rfl

theorem push_generic (h : Covers j (charts j)) (x g : G.Point S) :
    push (productMap x.eval g.eval) (genericPair G h) = pack ((parameter G h).app x) g := by
  apply Subtype.ext
  change (productMap x.eval g.eval).comp (Algebra.TensorProduct.map j (AlgHom.id K A)) =
    productMap (x.eval.comp j) g.eval
  apply Algebra.TensorProduct.ext'
  intro r a
  rw [AlgHom.comp_apply,Algebra.TensorProduct.map_tmul,productMap_apply_tmul,productMap_apply_tmul]
  rfl

theorem generic_detects (m : Homogeneous J (parameter G hc)) :
    Function.Injective (evaluateTest (genericPair G hc)) := by
  intro f g h
  apply Subtype.ext
  funext L p
  obtain ⟨T,_,_,l,x,hl,hx,_⟩ := m.cover (first p)
  let y := Point.extend l (second p)
  have he : push l p = push (productMap x.eval y.eval) (genericPair G hc) := by
    rw [push_generic,←hx]
    exact (congrArg (push l) (pack_parts p).symm).trans (push_pack l (first p) (second p))
  apply hl.injective
  change l (evaluateTest p f) = l (evaluateTest p g)
  rw [evaluate_nat,evaluate_nat,he,←evaluate_nat,←evaluate_nat,h]

theorem generic_specialize (g : G.Point K) (f : global (represented K (overGroup G (charts j)))) :
    specialize A g (evaluateTest (genericPair G hc) f) =
    evaluateTest (⟨j,hc⟩ : Test K (charts j) A) (onFunctions (prodSlice g (charts j)) f) := by
  rw [evaluate_nat]
  have e : push (specialize A g) (genericPair G hc) =
      pack (⟨j,hc⟩ : Test K (charts j) A) (base A g) :=
    push_generic hc G.generic (base A g)
  rw [e]
  rfl

#print axioms pair_val
#print axioms generic_detects
#print axioms generic_specialize

end
end QuotAtlas
