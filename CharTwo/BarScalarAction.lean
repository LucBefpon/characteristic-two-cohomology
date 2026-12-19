import CharTwo.BarScalarMatrix

/-!
# Base change for the rational cup action, on coefficients

For a functional on the extended coordinate ring and a functional
on its field of values we compute the resulting action on a class
directly on normalized cocycles. This applies without smoothness.
-/

namespace CharTwo.Bar.Change.Semilinear
noncomputable section
variable {K V L W : Type} [Field K] [Field L] [Algebra K L] [NonUnitalRing V] [Module K V]
    [NonUnitalRing W] [Module L W] [IsScalarTower K V V] [SMulCommClass K V V]
    [IsScalarTower L W W] [SMulCommClass L W W] {j : Change K L V W}
    [Module.Finite K V] (h : j.Semilinear)

theorem part_cls (u : L →ₗ[K] K) (p : H L W →+ H K V)
    (hp : ∀ c x, p (c • j.cohomology x) = u c • x) (z : cycles L W) :
    p (cls L W z) = cls K V (h.coeffCycle u z) := by
  obtain ⟨s,hs⟩ := h.expand_cycle z
  let t (i : Scalar.Idx K L) := h.coeffCycle ((Scalar.basis K L).coord i) z
  change ∑ i ∈ s, Scalar.basis K L i • j.cycle (t i) = z at hs
  have ht : h.coeffCycle u z = ∑ i ∈ s, u (Scalar.basis K L i) • t i := by
    apply Subtype.ext
    change h.coeff u ((cycles L W).val z) =
      (cycles K V).val (∑ i ∈ s, u (Scalar.basis K L i) • t i)
    rw [← hs,map_sum,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => h.coeff_smul u _ (t i).val
  rw [ht,← hs,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul (cls L W),map_smul (cls K V),← j.cohomology_cls,hp]

end
end CharTwo.Bar.Change.Semilinear

namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Bar.Relative
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]

def lowerDual (u : L →ₗ[K] K) (v : (G.extendField L).Dual) : G.Dual :=
  Dual.ofLin G <| u.comp ((v.lin.restrictScalars K).comp
    (Algebra.TensorProduct.includeRight (A := L) (B := A)).toLinearMap)

theorem lowerDual_apply (u : L →ₗ[K] K) (v : (G.extendField L).Dual) (a : A) :
    (G.lowerDual L u v).lin a = u (v.lin ((1:L) ⊗ₜ[K] a)) := rfl

variable [Algebra.FiniteType K A] [CharP K 2] [CharP L 2]
    {β : Type} [Fintype β] (b : Module.Basis β K G.Aug)

attribute [local instance] finiteAug

theorem scalarBar_shift (x : G.Aug) (f : Bar.Cochain K G.Aug) :
    Bar.Cochain.shift (G.scalarAug L x) (G.scalarBar L f) =
      G.scalarBar L (Bar.Cochain.shift x f) :=
  (G.barChange L).cochain_shift x f

theorem scalarBarTest_value {R : Type} [CommRing R] [Algebra L R] [Algebra K R]
    [IsScalarTower K L R] (g : (G.extendField L).Point R)
    (l : List G.Aug) (f : Bar.Cochain K G.Aug) :
    value (G.scalarAugBasis L b) ((G.extendField L).barTestMatrix (G.scalarAugBasis L b) g)
        (l.map (G.scalarAug L)) (G.scalarBar L f) =
      value b (G.barTestMatrix b (G.restrictPoint L R g)) l f := by
  induction l generalizing f with
  | nil =>
    rw [List.map_nil,value_nil,value_nil,show G.scalarBar L f [] = _ from G.scalarBar_apply L f [],
      ← IsScalarTower.algebraMap_apply]
  | cons x l ih =>
    rw [List.map_cons,value_cons,value_cons]
    exact Finset.sum_congr rfl fun i _ => by
      rw [G.scalarAugBasis_apply,G.scalarBar_shift,ih,G.scalarBarTestMatrix]

theorem scalarBar_value (l : List G.Aug) (f : Bar.Cochain K G.Aug) :
    value (G.scalarAugBasis L b) ((G.extendField L).barMatrix (G.scalarAugBasis L b))
        (l.map (G.scalarAug L)) (G.scalarBar L f) =
      (1:L) ⊗ₜ[K] value b (G.barMatrix b) l f := by
  have h := G.scalarBarTest_value L b (G.extendField L).generic l f
  rw [barTest_value,barTest_value,generic_eval,G.restrictPoint_eval,generic_eval] at h
  exact h

theorem scalarBarH_part (u : L →ₗ[K] K) (z : Bar.cycles L (G.extendField L).Aug) :
    (G.scalarBarH_extends L).part u (Bar.cls L (G.extendField L).Aug z) =
      Bar.cls K G.Aug ((G.barChange_semilinear L).coeffCycle u z) := by
  exact (G.barChange_semilinear L).part_cls u _ ((G.scalarBarH_extends L).part_smul u) z

theorem scalarBarH_action (u : L →ₗ[K] K) (v : (G.extendField L).Dual) (x : G.H) :
    (G.scalarBarH_extends L).part u
      ((G.extendField L).cupAction.rep.action v (G.scalarBarH L x)) =
        G.cupAction.rep.action (G.lowerDual L u v) x := by
  obtain ⟨z,rfl⟩ := Bar.cls_surjective K G.Aug x
  let b := Module.finBasis K G.Aug
  rw [G.scalarBarH_cls,(G.extendField L).cup_action_bar (G.scalarAugBasis L b),
    G.scalarBarH_part,G.cup_action_bar b]
  apply congrArg (Bar.cls K G.Aug)
  apply Subtype.ext
  apply Bar.Cochain.ext
  intro l
  exact congrArg (fun a => u (v.lin a)) (G.scalarBar_value L b l z.val)

end
end CharTwo.AffineGroup
