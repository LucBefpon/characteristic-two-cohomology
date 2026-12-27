import CharTwo.BarFunctorNatural
import CharTwo.FunctorTheorems

/-!
# Evaluation, symbols and geometric weights on a represented functor

The presentation over L is arbitrary. Characteristic two and finite type
in that presentation are consequences. For weights and degrees only L
needs to be algebraically closed.
-/

namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {F H J : GroupFunctor K}
    (L : Type) [Field L] [Algebra K L]

namespace GroupFunctor.Coordinates

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (P : F.Coordinates A) (Q : H.Coordinates B)
    {D E : Type} [CommRing D] [Algebra L D] [CommRing E] [Algebra L E]
    (X : (F.baseChange L).Coordinates D) (Y : (H.baseChange L).Coordinates E)
    (h : F.Reductive) (k : H.Reductive)

theorem scalar_theoremA :
    letI : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
    letI : Algebra.FiniteType L D := P.extended_finite L X
    let r := P.red h
    let t := X.red (P.reductive_baseChange L h)
    P.groupScheme.EvaluationAndSymbols r.smooth ∧
    X.groupScheme.EvaluationAndSymbols t.smooth ∧
    P.groupScheme.ScalarComparison L ∧ BarFunctor.ScalarActions L r ∧
    (∀ e d, BarFunctor.TensorChange L (P.extendedIso L X) r t e d) ∧
    ∀ d u, t.comparisonActions.Natural (r.extendField L).comparisonActions
      (P.extendedIso L X).hom d u := by
  let _ : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  let _ : Algebra.FiniteType L D := P.extended_finite L X
  let r := P.red h
  let t := X.red (P.reductive_baseChange L h)
  exact ⟨P.theoremA h,X.theoremA (P.reductive_baseChange L h),P.groupScheme.scalarComparison L,
    BarFunctor.scalarActions L r,BarFunctor.tensorChange L _ r t,t.rational_natural _ _⟩

theorem scalar_natural (v : F.Hom H) :
    letI : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
    letI : Algebra.FiniteType L D := P.extended_finite L X
    letI : Algebra.FiniteType L E := Q.extended_finite L Y
    BarFunctor.ChartNaturality L (P.extendedIso L X) (Q.extendedIso L Y)
      (P.induced Q v) (X.induced Y (v.baseChange L)) (P.red h) (Q.red k)
      (X.red (P.reductive_baseChange L h)) (Y.red (Q.reductive_baseChange L k)) := by
  let _ : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  let _ : Algebra.FiniteType L D := P.extended_finite L X
  let _ : Algebra.FiniteType L E := Q.extended_finite L Y
  exact BarFunctor.chartNaturality L _ _ _ _ _ _ _ _ (P.extendedIso_natural L Q X Y v)

variable [IsAlgClosed L]

theorem geometric_theoremB :
    letI : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
    letI : Algebra.FiniteType L D := P.extended_finite L X
    let r := X.red (P.reductive_baseChange L h)
    (∀ {m : ℕ} (T : X.groupScheme.Torus m) (ht : T.Maximal)
      (B : Subgroup (X.groupScheme.Point L)) (hb : X.groupScheme.Borel B),
      T.τ.range ≤ B → T.WeightsAt r ht hb) ∧
    Nonempty X.groupScheme.Flag ∧ ∀ W : X.groupScheme.Flag, Nonempty W.Data ∧
      ∀ d : W.Data, d.IndexConventions r ∧ d.WeightsAndDegrees r ∧
        X.groupScheme.extAction_graded.ModuleShift X.groupScheme.extInternal d.D d.D := by
  let _ : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  let _ : Algebra.FiniteType L D := P.extended_finite L X
  exact ⟨fun T ht B hb => X.theoremB (P.reductive_baseChange L h) T ht B hb,
    X.all_choices (P.reductive_baseChange L h)⟩

end GroupFunctor.Coordinates

end
end CharTwo
