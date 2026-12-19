import CharTwo.BarGradedPull
import CharTwo.BarGradedAction
import CharTwo.GradedActions

/-!
# The rational conjugation action on the order direct sum

The criterion concerns all coefficients of the coaction, including over
finite fields. The resulting quotient actions and their coordinate maps
are rational on arbitrary test algebras.
-/

noncomputable section

open scoped DirectSum
open CharTwo.Symbol

namespace CharTwo.AffineGroup

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

def OrderInduced (Y : G.AlgebraAction G.OrderSum) : Prop :=
  ∀ (i : ℤ) (x : G.T) (hx : x ∈ G.orderAt i) (u : G.Dual),
    ∃ h : G.tateAction.rep.action u x ∈ G.orderAt i,
      Y.rep.action u (G.orderTerm i x hx) = G.orderTerm i _ h

theorem orderInduced_iff {X : G.AlgebraAction G.GrT} (hX : G.InducedGrAction X)
    {Y : G.AlgebraAction G.OrderSum} :
    G.OrderInduced Y ↔ Y.Equivariant X G.orderSumEquiv.toAlgHom := by
  constructor
  · intro h
    apply AlgebraAction.equivariant_action.mpr
    intro u z
    change X.rep.action u (G.orderSumEquiv z) = G.orderSumEquiv (Y.rep.action u z)
    induction z using G.orderSum_induction with
    | zero => rw [map_zero,map_zero,map_zero,map_zero]
    | add z w hz hw => rw [map_add,map_add,hz,hw,map_add,map_add]
    | hom q x hx =>
      obtain ⟨hu,he⟩ := h q x (G.orderSpace_mem.mpr hx) u
      rw [he, G.orderSumEquiv_nat, G.orderSumEquiv_nat q _ (G.orderSpace_mem.mp hu)]
      exact (hX q x hx u).choose_spec
  · intro h i x hx u
    by_cases hi : i < 0
    · have hu : G.tateAction.rep.action u x ∈ G.orderAt i := by
        rw [G.orderAt_nonpos hi.le]
        exact Submodule.mem_top
      exact ⟨hu,by rw [G.orderTerm_negative hi, G.orderTerm_negative hi, map_zero]⟩
    obtain ⟨q,rfl⟩ : ∃ q : ℕ, i = ↑q := ⟨i.toNat,by omega⟩
    obtain ⟨hu,he⟩ := hX q x (G.orderSpace_mem.mp hx) u
    refine ⟨G.orderSpace_mem.mpr hu,G.orderSumEquiv.injective ?_⟩
    have ht (y : G.OrderSum) : X.rep.action u (G.orderSumEquiv y) =
        G.orderSumEquiv (Y.rep.action u y) := h.on_rep u y
    rw [← ht, G.orderSumEquiv_nat q x (G.orderSpace_mem.mp hx), G.orderSumEquiv_nat, he]

theorem InducedGrAction.direct {X : G.AlgebraAction G.GrT} (hX : G.InducedGrAction X) :
    G.OrderInduced (X.alongEquiv G.orderSumEquiv) :=
  (orderInduced_iff hX).mpr (X.alongEquiv_equivariant _)

theorem OrderInduced.unique {Y Z : G.AlgebraAction G.OrderSum}
    (h : G.OrderInduced Y) (k : G.OrderInduced Z) : Y.ρ = Z.ρ := by
  apply AlgHom.ext
  intro z
  apply Bar.FiniteGroup.slice_ext_right
  intro v
  let u := Dual.ofLin G v
  change Y.rep.action u z = Z.rep.action u z
  induction z using G.orderSum_induction with
  | zero => rw [map_zero,map_zero]
  | add z w hz hw => rw [map_add,map_add,hz,hw]
  | hom q x hx =>
    exact (h q x (G.orderSpace_mem.mpr hx) u).choose_spec.trans
      (k q x (G.orderSpace_mem.mpr hx) u).choose_spec.symm

theorem OrderInduced.quotients {Y : G.AlgebraAction G.OrderSum} (h : G.OrderInduced Y) :
    Representation.QuotientAction G.orderQuotient Y.rep G.tateAction.rep G.orderSpace
      (fun i => (G.higherOrder i).mkQ) := by
  apply Representation.quotientAction_of_terms
  · intro i
    exact Submodule.Quotient.mk_surjective _
  · exact fun i x u => h i x.val x.property u

theorem OrderInduced.graded {Y : G.AlgebraAction G.OrderSum} (h : G.OrderInduced Y)
    {i : ℤ} {z : G.OrderSum} (hz : z ∈ G.orderSummand i) (u : G.Dual) :
    Y.rep.action u z ∈ G.orderSummand i := by
  obtain ⟨a,rfl⟩ := hz
  obtain ⟨x,hx,rfl⟩ := G.orderClass_surjective i a
  obtain ⟨hu,he⟩ := h i x hx u
  exact ⟨_,he.symm⟩

end CharTwo.AffineGroup
