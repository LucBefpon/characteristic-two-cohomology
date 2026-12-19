import CharTwo.BarGradedOrderAction
import CharTwo.ChangeCoordinates
import CharTwo.RationalPullback

/-! # Equivariant pullback and changes of coordinates on the external order sum -/

noncomputable section

namespace CharTwo.AffineGroup

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {J : AffineGroup K B}

theorem orderTerm_congr (G : AffineGroup K A) {i : ℤ} {x y : G.T}
    {hx : x ∈ G.orderAt i} {hy : y ∈ G.orderAt i} (h : x = y) :
    G.orderTerm i x hx = G.orderTerm i y hy := by subst y; rfl

theorem Hom.orderSum_over (f : G.Hom J) {X : G.AlgebraAction G.OrderSum}
    {Y : J.AlgebraAction J.OrderSum} (hx : G.OrderInduced X) (hy : J.OrderInduced Y) :
    X.Over Y f f.pullOrderSum := by
  apply AlgebraAction.over_action.mpr
  intro u z
  induction z using J.orderSum_induction with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y a b => rw [map_add,map_add,a,b,map_add,map_add]
  | hom q x h =>
    obtain ⟨_,he⟩ := hy q x (J.orderSpace_mem.mpr h) (f.dual u)
    obtain ⟨_,ht⟩ := hx q (f.pullT x) (f.pull_orderAt (J.orderSpace_mem.mpr h)) u
    erw [f.pullOrderSum_term,he,ht,f.pullOrderSum_term]
    exact G.orderTerm_congr (AlgebraAction.over_action.mp f.tate_over u x)

namespace Isomorphism

variable (i : G.Isomorphism J)

def orderSum : J.OrderSum ≃ₐ[K] G.OrderSum :=
  AlgEquiv.ofAlgHom i.hom.pullOrderSum i.inv.pullOrderSum
    (by rw [← Hom.pullOrderSum_comp,i.left,Hom.pullOrderSum_id])
    (by rw [← Hom.pullOrderSum_comp,i.right,Hom.pullOrderSum_id])

theorem orderSum_apply (z : J.OrderSum) :
    i.orderSum z = i.hom.pullOrderSum z := rfl

theorem orderSum_degree (m : ℤ) (z : J.OrderSum) :
    i.orderSum z ∈ G.orderSummand m ↔ z ∈ J.orderSummand m := by
  refine ⟨fun h => ?_,fun h => i.hom.pullOrderSum_degree h⟩
  rw [← i.orderSum.symm_apply_apply z]
  exact i.inv.pullOrderSum_degree h

theorem orderSum_graded (z : J.OrderSum) :
    G.orderSumEquiv (i.orderSum z) = i.graded (J.orderSumEquiv z) :=
  i.hom.orderSum_natural z

theorem orderSum_term (m : ℤ) (x : J.T) (hx : x ∈ J.orderAt m) :
    i.orderSum (J.orderTerm m x hx) = G.orderTerm m (i.tate x) ((i.tate_filtered m x).mpr hx) :=
  i.hom.pullOrderSum_term m x hx

theorem orderSum_over {X : G.AlgebraAction G.OrderSum}
    {Y : J.AlgebraAction J.OrderSum} (hx : G.OrderInduced X) (hy : J.OrderInduced Y) :
    X.Over Y i.hom i.orderSum.toAlgHom ∧ Y.Over X i.inv i.orderSum.symm.toAlgHom :=
  ⟨i.hom.orderSum_over hx hy,i.inv.orderSum_over hy hx⟩

end Isomorphism

end CharTwo.AffineGroup
