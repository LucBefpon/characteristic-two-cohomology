import PhaseTwo.RepCFaceJoint

/-!
# Homogeneous highest-weight comparisons on an orbit quotient
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {J : Finset F.P} {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {f : B →ₐ[K] C}

open CharTwo.Vertex.Regular CharTwo.AstraSprint.Orbit

variable {P : G.AlgebraAction (d.GrW Y)} {Z : G.AlgebraAction (cartanFace d J)}
    {HB : ℤ → B → Prop} {HC : ℤ → C → Prop}

omit [Infinite K] in
theorem graded_image_stable (L : Grading (algebraMap K B) HB)
    (M : Grading (algebraMap K C) HC) (he : PointEquivariant X Y f)
    (hs : Function.Surjective f) (hdeg : ∀ q x, HB q x → HC q (f x))
    (hstab : ∀ q g x, HB q x → HB q (X.rep.onPoints g x))
    (q : ℤ) (g : G.Point K) (y : C) (hy : y ∈ M.part q) : Y.rep.onPoints g y ∈ M.part q := by
  obtain ⟨x,hx⟩ := hs y
  have heq : f (L.proj q x) = y := by
    rw [← proj_map L f M hdeg,hx]
    exact M.fixed hy
  rw [← heq,Y.act_rep,← he,← X.act_rep]
  exact hdeg _ _ (hstab q g _ (L.homogeneous q x))

theorem joint_equiv (r : Rows d J Y) (hP : RationalHeight d Y P)
    (he : RationalArrow P Z r.equiv.toAlgHom)
    (M : Grading (algebraMap K C) HC)
    (hd : ∀ (j : ℕ) z, faceDegreePart d J j (r.equiv z) ↔ d.inducedPiece Y (M.part j) z)
    (q : ℕ) (μ : F.P)
    (hs : ∀ g ∈ d.weights.torus, ∀ y ∈ M.part q, Y.rep.onPoints g y ∈ M.part q) :
    Nonempty (face_joint d J Z q μ ≃ₗ[K] ↥(M.part q ⊓ d.weight Y.rep μ : Submodule K C)) := by
  have hp (j : ℕ) (z : cartanFace d J) : faceDegreePart d J j z ↔
      ∀ m, ∃ x : (d.heightFiltration Y).space m, HC j x.val ∧
        (d.heightFiltration Y).term m x = (d.heightFiltration Y).component m (r.equiv.symm z) := by
    have h := hd j (r.equiv.symm z)
    rw [r.equiv.apply_symm_apply] at h
    refine h.trans ⟨?_,?_⟩
    · intro hw m
      obtain ⟨x,hx,hh,he⟩ := hw m
      exact ⟨⟨x,hx⟩,hh,he⟩
    intro hw m
    obtain ⟨x,hh,he⟩ := hw m
    exact ⟨x,x.property,hh,he⟩
  let E := Transfer.Associated.of_nat r.equiv.symm r.bottom (faceDegreeGrading d J) M hp
  exact ⟨(face_joint_space E hP he.symm M q μ hs).equiv (faceDegreeGrading d J) M⟩


end PhaseTwo.Rep
