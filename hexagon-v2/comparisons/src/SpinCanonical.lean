import SpinCliffordComparison
import CharTwo.FunctorLaws

/-!
# Canonical scheme isomorphisms between the different presentations of Clifford Spin
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

variable {B : Type} [CommRing B] [Algebra K B] {H : AffineGroup K B}
  [CharP K 2] {p : G.Hom (special K n alt)} {q : H.Hom (special K n alt)}
  {a : Axis p} {b : Axis q}

namespace Identification
variable (i : Identification a) (j : Identification b)

def changePoint (R : Type) [CommRing R] [Algebra K R] :=
  (i.equiv R).trans (j.equiv R).symm

theorem change_eq (x : G.Point R) : j.equiv R (i.changePoint j R x) = i.equiv R x :=
  (j.equiv R).apply_symm_apply _

theorem change_pull (x : G.Point R) :
    Point.extend x.eval (i.changePoint j A G.generic) = i.changePoint j R x := by
  apply (j.equiv R).injective
  rw [j.natural,i.change_eq,i.change_eq,← i.natural]
  rfl

def change : G.Hom H where
  pull := (i.changePoint j A G.generic).eval
  product := by
    intro T _ _ x y
    change Point.extend (x*y).eval (i.changePoint j A G.generic) =
      Point.extend x.eval (i.changePoint j A G.generic) * Point.extend y.eval (i.changePoint j A G.generic)
    rw [i.change_pull,i.change_pull,i.change_pull,map_mul]

theorem change_spin (x : G.Point R) :
    j.equiv R ((i.change j).point x) = i.equiv R x :=
  (congrArg (j.equiv R) (i.change_pull j x)).trans (i.change_eq j x)

theorem change_cancel : (j.change i).comp (i.change j) = Hom.id G := by
  apply Hom.generic_ext
  change (j.change i).point ((i.change j).point G.generic) = G.generic
  apply (i.equiv A).injective
  rw [j.change_spin,i.change_spin]

def compare : G.Isomorphism H :=
  ⟨i.change j,j.change i,i.change_cancel j,j.change_cancel i⟩

theorem change_axis {r : R} (hr : r^2 = 1) :
    (i.change j).point (a.point r hr) = b.point r hr := by
  apply (j.equiv R).injective
  rw [i.change_spin]
  exact Subtype.ext ((i.scalar hr).trans (j.scalar hr).symm)

theorem change_action : q.comp (i.change j) = p := by
  apply Hom.generic_ext
  apply toMatrix_injective
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  let := charP_of_injective_algebraMap (algebraMap K A).injective 2
  apply Matrix.mulVec_injective
  funext v
  apply ι_injective
  change ι ((toMatrix (q.point ((i.change j).point G.generic))).mulVec v) = _
  rw [← j.action,← i.action,i.change_spin]

attribute [local instance] special_finite

theorem change_ideal [Algebra.FiniteType K A] [Algebra.FiniteType K B] (r : ℕ) :
    Ideal.map (i.change j).pullN (Ideal.map q.pullN (rankIdeal K n r alt)) =
      Ideal.map p.pullN (rankIdeal K n r alt) := by
  rw [Ideal.map_mapₐ,← Hom.pullN_comp,i.change_action]

#print axioms compare
#print axioms change_action
#print axioms change_ideal
end Identification

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
