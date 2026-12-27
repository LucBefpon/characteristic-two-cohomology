import PhaseTwo.OrbitFieldStarFunctor

/-! Direct and iterated models have the same marked simples under the usual lattice comparison. -/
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
open OrbitFieldMarkedPair
variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    {F : (G.extendField L).Flag} (d : F.Data)
    {P : ((G.extendField E).extendField L).Flag} (b : P.Data)

theorem tower_star (F : (G.extendField L).Flag) (P : ((G.extendField E).extendField L).Flag)
    (σ : L ≃ₐ[K] L) (a : P.P) :
    (G.towerIso E L).pullWeights ((red.extendField E).extendField L) F P
      (CartanStar.based red P σ a) =
    star red F σ ((G.towerIso E L).pullWeights ((red.extendField E).extendField L) F P a) := by
  let w := HeightConjugate.action G σ
  let z := CartanStar.move G E σ
  obtain ⟨_,⟨c⟩⟩ := Isomorphism.inner_alignment (red.extendField L) (w.flag F) F
  obtain ⟨_,⟨k⟩⟩ := Isomorphism.inner_alignment ((red.extendField E).extendField L) (z.flag P) P
  rw [star_eq red F c,CartanStar.based_eq red P k]
  apply CartanStar.compare_alignments w z _ _ (red.extendField L) ((red.extendField E).extendField L)
    c k a
  intro x
  rw [show z = CartanStar.move G E σ from rfl,CartanStar.move_point,(G.towerIso E L).inv_point]
  rfl

variable [CharP K 2] [CharP E 2] (I : coneClosures (red.extendField E))

omit [IsAlgClosed L] in
theorem tower_ideal (v : ((G.extendField E).extendField L).Cone) :
    (G.towerIso E L).hom.pullN v ∈ (coneExtend red L E I).val ↔
      v ∈ (coneBase (red.extendField E) L I).val := by
  let w := HeightField.compose (coneModel red E) (coneModel (red.extendField E) L)
  let f := models w (coneModel red L)
  have he : (G.towerIso E L).hom.pullN = f.toAlgHom := by
    apply FieldTest.ext w
    intro a
    exact (G.tower_cone E L red.smooth a).trans (models_apply w (coneModel red L) a).symm
  rw [he,coneExtend_apply,coneTransition,transition,← Ideal.map_map]
  exact Ideal.apply_mem_of_equiv_iff (f := f.toRingEquiv)

theorem tower_mark (a : P.P) :
    (G.towerIso E L).pullWeights ((red.extendField E).extendField L) F P a ∈
      mark red d (coneExtend red L E I) ↔
        a ∈ mark (red.extendField E) b (coneBase (red.extendField E) L I) :=
  compare_mark red d _ (red.extendField E) b _ (G.towerIso E L) (tower_ideal red I) a

theorem tower_support (a : P.P) :
    (G.towerIso E L).pullWeights ((red.extendField E).extendField L) F P a ∈
      face d (mark red d (coneExtend red L E I)) ↔
        a ∈ face b (mark (red.extendField E) b (coneBase (red.extendField E) L I)) :=
  compare_support red d _ (red.extendField E) b _ (G.towerIso E L) (tower_ideal red I) a

end
end PhaseTwo.OrbitFieldStar
