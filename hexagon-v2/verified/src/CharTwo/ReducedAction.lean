import CharTwo.ActionMaps
import CharTwo.EvaluationMaps

/-!
# Descending the action to a reduced stable closed subscheme

We only need preservation of its equations on reduced test algebras.
The resulting action is defined on every test algebra. Thus it makes
sense in particular to restrict it to the nonreduced first kernel.
-/
namespace CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] {G : AffineGroup K A}
  (X : G.AlgebraAction B) (I : Ideal B)

/-- Stability on reduced test rings is enough for passage to the radical. -/
def Preserves : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] [IsReduced R] (p : B →ₐ[K] R) (g : G.Point R),
    I ≤ RingHom.ker p → I ≤ RingHom.ker (X.point p g)

variable [Algebra.FiniteType K A] (s : G.Smooth) (h : X.Preserves I)

include s h in
theorem reduced_ker : I.radical ≤ RingHom.ker
    (X.point ((includeLeft (B := A)).comp (Ideal.Quotient.mkₐ K I.radical))
      (⟨includeRight⟩ : G.Point ((B ⧸ I.radical) ⊗[K] A))) := by
  let := reduced_quotient I
  let := s.reduced_tensor (B ⧸ I.radical)
  apply radical_le_ker _ _ inferInstance
  apply h
  intro x hx
  have e : Ideal.Quotient.mkₐ K I.radical x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical hx)
  exact (congrArg (includeLeft (S := K) (B := A)) e).trans (map_zero _)

def reducedCoact : (B ⧸ I.radical) →ₐ[K] (B ⧸ I.radical) ⊗[K] A :=
  Ideal.Quotient.liftₐ _ _ (fun _ hx => X.reduced_ker I s h hx)

theorem reduced_rule {R : Type} [CommRing R] [Algebra K R]
    (p : (B ⧸ I.radical) →ₐ[K] R) (g : G.Point R) :
    (actValue (X.reducedCoact I s h) p g).comp (Ideal.Quotient.mkₐ K I.radical) =
      X.point (p.comp (Ideal.Quotient.mkₐ K I.radical)) g := by
  let q := Ideal.Quotient.mkₐ K I.radical
  let u : G.Point ((B ⧸ I.radical) ⊗[K] A) := ⟨includeRight⟩
  let a := productMap p g.eval
  change a.comp (X.point ((includeLeft (B := A)).comp q) u) = _
  have hl : a.comp ((includeLeft (B := A)).comp q) = p.comp q :=
    AlgHom.ext fun b => product_left p g.eval (q b)
  have hr : Point.extend a u = g := Point.ext (AlgHom.ext (product_right p g.eval))
  rw [point_extend, hl, hr]

def reducedAction : G.AlgebraAction (B ⧸ I.radical) :=
  X.descend (Ideal.Quotient.mkₐ K I.radical) (Ideal.Quotient.mkₐ_surjective K _)
    (X.reducedCoact I s h) (fun _ _ _ => X.reduced_rule I s h)

theorem reduced_equivariant :
    X.Equivariant (X.reducedAction I s h) (Ideal.Quotient.mkₐ K I.radical) :=
  fun _ _ => X.reduced_rule I s h _ _

end
end CharTwo.AffineGroup.AlgebraAction
