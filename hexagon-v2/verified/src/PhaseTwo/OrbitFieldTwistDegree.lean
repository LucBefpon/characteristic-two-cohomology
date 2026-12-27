import PhaseTwo.OrbitFieldTwistTransitions
import PhaseTwo.OrbitFieldPolynomial

/-! # Base change of each polynomial degree and each order of vanishing -/

namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit FrobeniusAction
variable [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)
open Presentation
variable {E D : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D]
    {y : Null ((G.extendField E).extendField D)}
    (u : ConeForm (red.extendField E) (I.map (G.scalarCone E red.smooth)) y)
    (v : GroupForm (red.extendField E) (J.map (G.scalarI E)) y)
    (t : Forms (red.extendField E) (I.map (G.scalarCone E red.smooth))
      (J.map (G.scalarI E)) y)
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees HeightField


theorem ConeForm.polynomial_toForm (q : ℕ) :
    extendSpace (c.toForm_extends u) (c.polynomial q) = u.polynomial q := by
  have he : c.polynomial q = (G.FirstExtq q).map c.fromExt.toLinearMap :=
    Submodule.ext fun a => c.polynomial_lift q a
  have hb : extendSpace (G.scalarExt_extends E) (G.FirstExtq q) =
      (G.extendField E).FirstExtq q := G.extendExt_degree E q
  rw [he,HeightKernel.extend_image (G.scalarExt_extends E) (c.toForm_extends u)
    (p := c.fromExt) (q := u.fromExt) (fun b => (c.toForm_ext u b).symm),hb]
  exact Submodule.ext fun a => (u.polynomial_lift q a).symm

theorem ConeForm.polynomial_toForm_iff (q : ℕ) (a : c.ring) :
    c.toForm u a ∈ u.polynomial q ↔ a ∈ c.polynomial q := by
  rw [← c.polynomial_toForm u,mem_ground_extend]

theorem GroupForm.filtration_toForm (n : ℕ) :
    (g.filtration n).map (g.toForm v) = v.filtration n :=
  comap_map (g.toForm_extends v) (group_presentation (red := red) v).scalar_quotient
    (vertex_power (J := J) (L := E) rfl n) g.ring.val v.ring.val (g.toForm_val v)

theorem GroupForm.filtration_toForm_iff (n : ℕ) (b : g.ring) :
    g.toForm v b ∈ v.filtration n ↔ b ∈ g.filtration n := by
  rw [← g.filtration_toForm v,(g.toForm_extends v).map_mem_iff]

end
end PhaseTwo.OrbitField
