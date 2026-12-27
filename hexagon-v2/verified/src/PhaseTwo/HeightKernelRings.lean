import PhaseTwo.HeightKernelBase
import CharTwo.DerivedScalarAction
import CharTwo.BarFunctorScalar

/-! # Height of restriction kernels for arbitrary algebraic group homomorphisms -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightField
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {L : AffineGroup K A} {G : AffineGroup K B}
    {X : G.AlgebraAction C} {Y : L.AlgebraAction D} {ι : L.Hom G}
    {F : L.Flag} {d : F.Data}
open CharTwo.AstraSprint.Levi
open scoped TensorProduct
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redL : L.Reductive) (ι : L.Hom G)
    {E : Type} [Field E] [Algebra K E] [CharP E 2]


abbrev extStage (m : ℤ) : Submodule K G.FirstExt :=
  stage redL (G.extAction.alongHom ι) ι.pullExt m

abbrev tateStage (m : ℤ) : Submodule K G.T :=
  stage redL (G.tateAction.alongHom ι) ι.pullT m

theorem ext_stable (m : ℤ) (u : L.Dual) (x : G.FirstExt) (hx : x ∈ extStage redL ι m) :
    (G.extAction.alongHom ι).rep.action u x ∈ extStage redL ι m := by
  apply stage_stable redL (U := G.extAction.alongHom ι) (f := ι.pullExt) (Y := L.extAction) _ m u x hx
  exact AlgebraAction.equivariant_action.mpr fun v a => by
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp ι.ext_over v a

omit [Algebra.FiniteType K B] in
theorem tate_stable (m : ℤ) (u : L.Dual) (x : G.T) (hx : x ∈ tateStage redL ι m) :
    (G.tateAction.alongHom ι).rep.action u x ∈ tateStage redL ι m := by
  apply stage_stable redL (U := G.tateAction.alongHom ι) (f := ι.pullT) (Y := L.tateAction) _ m u x hx
  exact AlgebraAction.equivariant_action.mpr fun v a => by
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp ι.tate_over v a

variable (E)

theorem ext_scalar (m : ℤ) :
    extendSpace (G.scalarExt_extends E) (extStage redL ι m) =
      extStage (redL.extendField E) (ι.scalarExtension E) m :=
  stage_scalar (U := G.extAction.alongHom ι)
    (W := (G.extendField E).extAction.alongHom (ι.scalarExtension E)) (G.scalarExt_extends E) (L.scalarExt_extends E) (ι.scalarExt_natural E)
    (along_scalar _ (G.scalarExt_coaction E) ι) redL m

omit [Algebra.FiniteType K B] in
theorem tate_scalar (m : ℤ) :
    extendSpace (G.scalarT_extends E) (tateStage redL ι m) =
      tateStage (redL.extendField E) (ι.scalarExtension E) m :=
  stage_scalar (U := G.tateAction.alongHom ι)
    (W := (G.extendField E).tateAction.alongHom (ι.scalarExtension E)) (G.scalarT_extends E) (L.scalarT_extends E) (BarFunctor.pullT_scalar ι E)
    (along_scalar _ (G.scalarT_coaction E) ι) redL m

def extEquiv (m : ℤ) : E ⊗[K] (extStage redL ι m) ≃ₗ[E]
    extStage (redL.extendField E) (ι.scalarExtension E) m :=
  restrictSpace _ _ _ (ext_scalar redL ι E m)

def tateEquiv (m : ℤ) : E ⊗[K] (tateStage redL ι m) ≃ₗ[E]
    tateStage (redL.extendField E) (ι.scalarExtension E) m :=
  restrictSpace _ _ _ (tate_scalar redL ι E m)

theorem extEquiv_tmul (m : ℤ) (c : E) (x : extStage redL ι m) :
    (extEquiv redL ι E m (c ⊗ₜ[K] x)).val = c • G.scalarExt E x.val :=
  (G.scalarExt_extends E).equiv_tmul c x.val

omit [Algebra.FiniteType K B] in
theorem tateEquiv_tmul (m : ℤ) (c : E) (x : tateStage redL ι m) :
    (tateEquiv redL ι E m (c ⊗ₜ[K] x)).val = c • G.scalarT E x.val :=
  (G.scalarT_extends E).equiv_tmul c x.val


end
end PhaseTwo.HeightKernel
