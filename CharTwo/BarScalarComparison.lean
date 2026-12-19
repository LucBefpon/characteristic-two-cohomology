import CharTwo.BarScalarDistribution
import CharTwo.BarScalarChain
import CharTwo.BarAdjointMatrix
import CharTwo.ScalarCone

/-!
# Scalar extension and the bar comparison

The extension in every slot of a normalized cochain induces on the
polynomial model the given scalar extension of linear jets. Therefore
the induced map on cup cohomology agrees with scalar extension via the
identity-ideal filtration.
-/

namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open MvPolynomial
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem finiteAug : Module.Finite K G.Aug := by
  let := G.finite_dist
  let e : G.Aug →ₗ[K] G.Dist := {
    toFun := Subtype.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective e Subtype.val_injective

attribute [local instance] finiteAug

def barChange : Bar.Change K L G.Aug (G.extendField L).Aug where
  into := G.scalarAug L
  mul := G.scalarAug_mul L
  span := G.scalarAug_span L
  lift u := by
    obtain ⟨a,rfl⟩ := G.evalAug_surjective u
    exact ⟨_,G.scalarAug_eval L a⟩

def scalarBar : Bar.Cochain K G.Aug →+* Bar.Cochain L (G.extendField L).Aug :=
  (G.barChange L).cochain

theorem scalarBar_apply (f : Bar.Cochain K G.Aug) (l : List G.Aug) :
    G.scalarBar L f (l.map (G.scalarAug L)) = algebraMap K L (f l) :=
  (G.barChange L).cochain_apply f l

theorem scalarBar_unique {f : Bar.Cochain K G.Aug} {g : Bar.Cochain L (G.extendField L).Aug}
    (h : ∀ l : List G.Aug, g (l.map (G.scalarAug L)) = algebraMap K L (f l)) :
    g = G.scalarBar L f :=
  (G.barChange L).unique fun l => (h l).trans (G.scalarBar_apply L f l).symm

theorem scalarBar_d (f : Bar.Cochain K G.Aug) :
    Bar.d _ _ (G.scalarBar L f) = G.scalarBar L (Bar.d _ _ f) :=
  (G.barChange L).cochain_d f

theorem scalarBar_part (q : ℕ) (f : Bar.Cochain K G.Aug) :
    Bar.part _ _ q (G.scalarBar L f) = G.scalarBar L (Bar.part _ _ q f) :=
  (G.barChange L).cochain_part q f

theorem scalarBar_letter (a : A) :
    G.scalarBar L (Bar.letter (G.evalAug a)) =
      Bar.letter ((G.extendField L).evalAug (Scalar.incl K L A a)) :=
  (G.barChange L).cochain_letter (G.scalarAug_eval L a)

def scalarBarCycles : Bar.cycles K G.Aug →+* Bar.cycles L (G.extendField L).Aug :=
  (G.barChange L).cycle

def scalarBarH : G.H →+* (G.extendField L).H := (G.barChange L).cohomology

theorem scalarBarH_cls (z : Bar.cycles K G.Aug) :
    G.scalarBarH L (Bar.cls K G.Aug z) = Bar.cls L (G.extendField L).Aug (G.scalarBarCycles L z) := rfl

theorem scalarBarH_component (q : ℕ) (x : G.H) :
    Bar.component L (G.extendField L).Aug q (G.scalarBarH L x) = G.scalarBarH L (Bar.component K G.Aug q x) :=
  (G.barChange L).cohomology_component q x

theorem scalarBarH_degree {q : ℕ} {x : G.H} (hx : x ∈ G.Hq q) :
    G.scalarBarH L x ∈ (G.extendField L).Hq q :=
  (G.barChange L).cohomology_degree hx

theorem diagonal_evalAug (a : A) :
    Bar.diagonal G.model.v (Bar.letter (G.evalAug a)) = G.linearJet a := by
  rw [Bar.diagonal_letter,G.linearJet_expand]
  exact Finset.sum_congr rfl fun i _ => congrArg (X i * ·)
    (congrArg C (G.evalAug_generator _ (G.lieBasis i)))

variable (s : G.Smooth)

theorem scalarQ_diagonal (f : Bar.Cochain K G.Aug) :
    G.scalarQ L s (Bar.diagonal G.model.v f) =
      Bar.diagonal (G.extendField L).model.v (G.scalarBar L f) := by
  induction f using Bar.induction_letters with
  | scalar c =>
    rw [AlgHom.commutes,(G.scalarQ_extends L s).scalar,
      show G.scalarBar L (algebraMap K _ c) = _ from (G.barChange L).cochain_scalar c,
      AlgHom.commutes]
  | one u =>
    obtain ⟨a,rfl⟩ := G.evalAug_surjective u
    rw [G.scalarBar_letter,G.diagonal_evalAug,diagonal_evalAug,G.scalarQ_linear]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul f g hf hg => rw [map_mul,map_mul,map_mul,map_mul,hf,hg]

theorem scalarBarH_comparison (x : G.H) :
    (G.extendField L).comparison (G.scalarBarH L x) =
      Scalar.mapH G.polyD (G.extendField L).polyD (G.scalarQ L s) (G.scalarQ_d L s) (G.comparison x) := by
  obtain ⟨z,rfl⟩ := Bar.cls_surjective K G.Aug x
  rw [G.scalarBarH_cls,comparison_cls,comparison_cls,Scalar.mapH_cls]
  exact congrArg (G.extendField L).polyD.cls (Subtype.ext (G.scalarQ_diagonal L s z.val).symm)

theorem scalarH_comparison (x : G.H) :
    (G.extendField L).comparison (G.scalarH L s x) =
      Scalar.mapH G.polyD (G.extendField L).polyD (G.scalarQ L s) (G.scalarQ_d L s) (G.comparison x) := by
  obtain ⟨x,rfl⟩ := (G.adicCupIso s).surjective x
  rw [G.scalarH_adicCupIso]
  change (G.extendField L).comparison ((G.extendField L).comparison.symm _) =
    Scalar.mapH G.polyD (G.extendField L).polyD (G.scalarQ L s) (G.scalarQ_d L s)
      (G.comparison (G.comparison.symm (G.adicCohomologyIso s x)))
  rw [AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
  obtain ⟨z,rfl⟩ := G.adicD.cls_surjective x
  exact congrArg (G.extendField L).polyD.cls (Subtype.ext (G.scalarQ_adicIso L s z.val).symm)

theorem scalarH_eq_bar : G.scalarH L s = G.scalarBarH L := by
  apply RingHom.ext
  intro x
  apply (G.extendField L).comparison.injective
  rw [G.scalarH_comparison L s,G.scalarBarH_comparison L s]

theorem scalarH_cls (z : Bar.cycles K G.Aug) :
    G.scalarH L s (Bar.cls K G.Aug z) = Bar.cls L (G.extendField L).Aug (G.scalarBarCycles L z) := by
  rw [G.scalarH_eq_bar,G.scalarBarH_cls]

theorem extendH_cls (c : L) (z : Bar.cycles K G.Aug) :
    G.extendH L s (c ⊗ₜ[K] Bar.cls K G.Aug z) = c • Bar.cls L (G.extendField L).Aug (G.scalarBarCycles L z) := by
  rw [G.extendH_tmul,G.scalarH_cls]

end
end CharTwo.AffineGroup
