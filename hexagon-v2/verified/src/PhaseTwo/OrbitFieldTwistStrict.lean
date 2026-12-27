import PhaseTwo.OrbitFieldTwistOrder

/-! # Graded coactions commute with arbitrary scalar extension and preserve all degrees -/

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


theorem GroupForm.toGr_twist (a : Gr g.filtration) :
    v.gradeTwist.ρ (g.toGr v a) =
      FrobeniusAction.change (G := G) red.smooth (g.toGr_extends v) (g.gradeTwist.ρ a) :=
  quotient_change red.smooth (G.scalarGrT_extends E) (g.toGr_extends v)
    g.fromGr_surj g.twist_gr v.twist_gr (g.toGr_gr v) (graded_change E red) a

theorem GroupForm.toGr_representation (a : Gr g.filtration) :
    v.gradeRep.ρ (g.toGr v a) = (g.toGr_extends v).coactionMap A (g.gradeRep.ρ a) :=
  (change_iff red.smooth (g.toGr_extends v) g.grade_factor v.grade_factor).mp (g.toGr_twist v) a

theorem GroupForm.twist_grade (q : ℕ) :
    g.gradeTwist.rep.CoeffStable (grade K g.filtration q) := by
  intro u a ha
  obtain ⟨b,hb,rfl⟩ := (mem_grade K _).mp ha
  rw [g.twist_term]
  exact (mem_grade K _).mpr ⟨_,_,rfl⟩

theorem Forms.twist_polynomial (q : ℕ) :
    f.cone.twist.rep.CoeffStable (f.cone.polynomial q) := by
  intro u a ha
  obtain ⟨b,rfl⟩ := f.symbols.surjective a
  have he := Equivariant.on_rep f.twist_symbols.forward u b
  simp only [AlgEquiv.coe_toAlgHom] at he
  rw [he,f.symbols_degree]
  exact f.group.twist_grade q u b ((f.symbols_degree q b).mp ha)

theorem ConeForm.twist_polynomial (q : ℕ) :
    c.twist.rep.CoeffStable (c.polynomial q) := c.pair.twist_polynomial q

end
end PhaseTwo.OrbitField
