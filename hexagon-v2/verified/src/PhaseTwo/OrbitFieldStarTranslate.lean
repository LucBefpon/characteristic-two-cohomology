import PhaseTwo.OrbitFieldStarAligned
import PhaseTwo.OrbitFieldStarBased
import PhaseTwo.OrbitFieldStarWitness

/-! The star action transports the surviving weights of every geometric orbit. -/
namespace PhaseTwo.OrbitFieldStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Highest CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open OrbitField OrbitFieldLabels Orbit
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 890000
variable {K A L : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType K A]
    (red : G.Reductive)
variable [CharP K 2] {F : (G.extendField L).Flag} (d : F.Data)
    (σ : L ≃ₐ[K] L) {x y : Null (G.extendField L)} {P Q : Finset F.P}

theorem move_face (e : translate (coneModel red L) σ (coneIdeal x) = coneIdeal y)
    (tx : FaceConclusion.{0} (red.extendField L) d P (lieAct (red.extendField L) x)
      (lieU (red.extendField L) x))
    (ty : FaceConclusion.{0} (red.extendField L) d Q (lieAct (red.extendField L) y)
      (lieU (red.extendField L) y))
    (a : F.P) (ha : a ∈ face d P) : star red F σ a ∈ face d Q := by
  obtain ⟨v,hv,hw,hn⟩ := (witness tx a).mp ha
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment (red.extendField L)
    ((HeightConjugate.action G σ).flag F) F
  rw [star_eq red F c,witness ty]
  refine ⟨_,?_,?_,translated_action red σ e g v hn⟩
  · exact upper σ (G.scalarBarH_extends L) (X := G.cupAction)
      (Y := (G.extendField L).cupAction) (G.scalarBarH_coaction L) c hv
  exact weight σ (G.scalarBarH_extends L) (X := G.cupAction)
    (Y := (G.extendField L).cupAction) (G.scalarBarH_coaction L) c d a hw

theorem star_face (e : translate (coneModel red L) σ (coneIdeal x) = coneIdeal y)
    (tx : FaceConclusion.{0} (red.extendField L) d P (lieAct (red.extendField L) x)
      (lieU (red.extendField L) x))
    (ty : FaceConclusion.{0} (red.extendField L) d Q (lieAct (red.extendField L) y)
      (lieU (red.extendField L) y))
    (a : F.P) : star red F σ a ∈ face d Q ↔ a ∈ face d P := by
  refine ⟨fun ha => ?_,move_face red d σ e tx ty a⟩
  have hv : translate (coneModel red L) σ⁻¹ (coneIdeal y) = coneIdeal x := by
    rw [← e,← translate_mul,inv_mul_cancel,translate_one]
  have h := move_face red d σ⁻¹ hv ty tx _ ha
  rwa [← star_mul,inv_mul_cancel,star_one] at h

end
end PhaseTwo.OrbitFieldStar
