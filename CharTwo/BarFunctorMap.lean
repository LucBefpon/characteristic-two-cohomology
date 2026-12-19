import CharTwo.BarFunctorField
import CharTwo.GroupFunctorReductive
import CharTwo.BarScalarNatural
import CharTwo.ScalarReductive

/-!
# Compatibility of reconstruction with change of field on morphisms

For any natural transformation, taking its coordinate map after the
field extension gives the tensor product of the original map with L.
The geometric hypotheses pass to the extended functor.
-/

namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {F H J : GroupFunctor K}
    (L : Type) [Field L] [Algebra K L]

namespace AffineGroup.Hom
variable {G : AffineGroup K A} {D : AffineGroup K B}

theorem scalarExtension_point (f : G.Hom D) {R : Type} [CommRing R]
    [Algebra L R] [Algebra K R] [IsScalarTower K L R] (x : (G.extendField L).Point R) :
    D.restrictPoint L R ((f.scalarExtension L).point x) =
      f.point (G.restrictPoint L R x) := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  rw [D.restrictPoint_eval,point_eval,point_eval,G.restrictPoint_eval,f.scalarExtension_pull]

end AffineGroup.Hom

namespace GroupFunctor.Coordinates
variable (P : F.Coordinates A) (Q : H.Coordinates B)

theorem induced_pull_of_realizes {G : AffineGroup K A} {D : AffineGroup K B}
    (hg : P.Realizes G) (hd : Q.Realizes D) (t : F.Hom H) (f : G.Hom D)
    (ht : ∀ {R : Type} [CommRing R] [Algebra K R] (x : G.Point R),
      hd.equiv R (f.point x) = t.app R (hg.equiv R x)) : (P.induced Q t).pull = f.pull := by
  apply (Q.chart A).injective
  have h₁ : Q.chart A (P.induced Q t).pull = t.app A (P.chart A (AlgHom.id K A)) :=
    P.induced_point Q t P.groupScheme.generic
  have h₂ : Q.chart A f.pull = t.app A (P.chart A (AlgHom.id K A)) := ht G.generic
  exact h₁.trans h₂.symm

theorem induced_basePoints (t : F.Hom H) {R : Type} [CommRing R] [Algebra L R]
    (x : (P.groupScheme.extendField L).Point R) :
    Q.basePoints L R (((P.induced Q t).scalarExtension L).point x) =
      (t.baseChange L).app R (P.basePoints L R x) := by
  let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
  let _ : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (congrArg (Q.points R) ((P.induced Q t).scalarExtension_point L x)).trans
    (P.induced_point Q t (P.groupScheme.restrictPoint L R x))

theorem induced_baseChange_pull (t : F.Hom H) :
    ((P.baseChange L).induced (Q.baseChange L) (t.baseChange L)).pull =
      ((P.induced Q t).scalarExtension L).pull :=
  (P.baseChange L).induced_pull_of_realizes (Q.baseChange L)
    (P.realizes_baseChange L) (Q.realizes_baseChange L) _ _ (fun x => P.induced_basePoints L Q t x)

theorem induced_tmul (t : F.Hom H) (c : L) (b : B) :
    ((P.baseChange L).induced (Q.baseChange L) (t.baseChange L)).pull (c ⊗ₜ[K] b) =
      c ⊗ₜ[K] (P.induced Q t).pull b := by
  rw [P.induced_baseChange_pull L Q t]
  exact (P.induced Q t).scalarExtension_pull L c b

include P in
theorem reductive_baseChange (h : F.Reductive) : (F.baseChange L).Reductive := by
  rw [(P.baseChange L).reductive_iff,P.reconstruct_baseChange L]
  exact (P.reductive_iff.mp h).extendField L

end GroupFunctor.Coordinates

end
end CharTwo
