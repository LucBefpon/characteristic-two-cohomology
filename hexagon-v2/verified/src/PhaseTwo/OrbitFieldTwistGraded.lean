import PhaseTwo.OrbitFieldTwistDegree
import CharTwo.BarFunctorDegree

/-! # All graded pieces and the actual symbol isomorphism commute with base change -/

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


def GroupForm.toGr : Gr g.filtration →+* Gr v.filtration :=
  Scalar.graded (g.toForm v) (g.filtration_toForm v)

theorem GroupForm.toGr_extends : Scalar.Extends K E (g.toGr v) :=
  (g.toForm_extends v).graded (g.filtration_toForm v)

theorem GroupForm.toGr_term (q : ℕ) (b : g.ring) (hb : b ∈ g.filtration q) :
    g.toGr v (term g.filtration q b hb) =
      term v.filtration q (g.toForm v b) ((g.filtration_toForm_iff v q b).mpr hb) :=
  Scalar.graded_term (g.toForm v) (g.filtration_toForm v) hb

theorem GroupForm.toGr_gr (z : G.GrT) :
    g.toGr v (g.fromGr z) = v.fromGr (G.scalarGrT E z) := by
  induction z using gr_induction G.F with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | hom n a ha =>
    rw [g.fromGr_term,g.toGr_term,scalarGrT,Scalar.graded_term,GroupForm.fromGr_term]
    exact term_congr _ (g.toForm_tate v a)

theorem GroupForm.grade_toGr (q : ℕ) :
    extendSpace (g.toGr_extends v) (grade K g.filtration q) = grade E v.filtration q := by
  have he : grade K g.filtration q = (grade K G.F q).map g.fromGr.toLinearMap :=
    Submodule.ext fun a => g.fromGr_strict q a
  have hb : extendSpace (G.scalarGrT_extends E) (grade K G.F q) =
      grade E (G.extendField E).F q := BarFunctor.extendGrT_degree E G q
  rw [he,HeightKernel.extend_image (G.scalarGrT_extends E) (g.toGr_extends v)
    (p := g.fromGr) (q := v.fromGr) (fun z => (g.toGr_gr v z).symm),hb]
  exact Submodule.ext fun a => (v.fromGr_strict q a).symm

theorem GroupForm.grade_toGr_iff (q : ℕ) (z : Gr g.filtration) :
    g.toGr v z ∈ grade E v.filtration q ↔ z ∈ grade K g.filtration q := by
  rw [← g.grade_toGr v,mem_ground_extend]

theorem Forms.toForm_symbols (z : Gr f.group.filtration) :
    f.cone.toForm t.cone (f.symbols z) = t.symbols (f.group.toGr t.group z) := by
  obtain ⟨b,rfl⟩ := f.group.fromGr_surj z
  rw [GroupForm.toGr_gr,f.symbols_apply,t.symbols_apply,ConeForm.toForm_ext,
    red.scalarExt_symbol E]

end
end PhaseTwo.OrbitField
