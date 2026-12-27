import PhaseTwo.OrbitFieldInvariantBase
import PhaseTwo.OrbitFieldStrict

/-! # Order at one on the invariant quotient, including strictness of the Tate map -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees
open Presentation
variable (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)

namespace GroupForm

abbrev filtration := subFilt (nZ J) g.ring

theorem filtration_base (n : ℕ) :
    (g.filtration n).map g.scalar = orderAtOne (red.extendField L) x n :=
  comap_map g.scalar_extends g.presentation.scalar_quotient (vertex_power g n)
    g.ring.val (groupRing (red.extendField L) x).val g.scalar_val

theorem order_is_image (n : ℕ) (a : g.ring) :
    a ∈ g.filtration n ↔ ∃ t ∈ G.F n, g.fromTate t = a :=
  strict_descend (G.scalarT_extends L) g.scalar_extends (G.scalarT_F L n) (g.filtration_base n)
    g.fromTate (Orbit.fromTate (red.extendField L) x) (fun t => (g.scalar_tate t).symm)
    (Orbit.order_is_image (red.extendField L) x n) a

theorem filtered (n : ℕ) (t : G.T) (ht : t ∈ G.F n) : g.fromTate t ∈ g.filtration n :=
  (g.order_is_image n _).mpr ⟨t,ht,rfl⟩

def scalarGr : Gr g.filtration →+* Gr (orderAtOne (red.extendField L) x) :=
  Scalar.graded g.scalar g.filtration_base

theorem graded_extends : Scalar.Extends K L g.scalarGr :=
  g.scalar_extends.graded g.filtration_base

theorem scalarGr_incl (z : Gr g.filtration) :
    grIncl (nZ (groupIdeal (red.extendField L) x)) (groupRing (red.extendField L) x)
      (g.scalarGr z) = vertex g (grIncl (nZ J) g.ring z) := by
  induction z using gr_induction g.filtration with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | hom n a ha =>
    rw [scalarGr,Scalar.graded_term,grIncl_term,grIncl_term]
    exact (Scalar.graded_term _ (vertex_power g) (n := n) (a := a.val) ha).symm

end GroupForm
end
end PhaseTwo.OrbitField
