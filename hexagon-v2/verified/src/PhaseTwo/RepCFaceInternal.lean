import PhaseTwo.RepCFaceProjection

/-!
# Internal degree after restriction

A projected comparison between height-graded algebras still identifies the
internal homogeneous pieces, provided the ambient comparison does.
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

variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {J : Finset F.P} {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {f : B →ₐ[K] C}

open CharTwo.Vertex.Regular CharTwo.AstraSprint.Orbit

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem face_internal {HB : ℤ → B → Prop} {HC : ℤ → C → Prop}
    {v : d.HeightIso X} {hJ : J ⊆ d.roots} {he : PointEquivariant X Y f}
    {Q : G.AlgebraAction (d.GrW X)} {Z : G.AlgebraAction (cartanFace d J)}
    {P : G.AlgebraAction (d.GrW Y)} {r : Rows d J Y}
    (a : FaceRestriction v hJ Q Z he P r)
    (hs : ∀ m : ℤ, (d.W X.rep m).map f.toLinearMap = d.W Y.rep m)
    (L : Grading (algebraMap K B) HB) (M : Grading (algebraMap K C) HC)
    (hstab : ∀ q g x, HB q x → HB q (X.rep.onPoints g x))
    (hdeg : ∀ q x, HB q x → HC q (f x))
    (hcart : ∀ (q : ℕ) z, v.equiv z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece X (L.part q) z)
    (q : ℤ) (z : d.GrW Y) :
    faceDegreePart d J q (r.equiv z) ↔ d.inducedPiece Y (M.part q) z := by
  let D := v.associated L hcart
  have hp (m j : ℤ) (y : C) (hy : y ∈ (d.heightFiltration Y).space m) :
      M.proj j y ∈ (d.heightFiltration Y).space m := by
    change y ∈ d.W Y.rep m at hy
    rw [← hs] at hy
    obtain ⟨x,hx,e⟩ := hy
    change f x = y at e
    rw [← e,proj_map L f M hdeg]
    exact he.map_W (proj_preserves_W d L hstab m j x hx)
  have hf (j : ℤ) (w : cartanFace d J) (hw : faceDegreePart d J j w) (m : ℤ) :
      ∃ t : (d.heightFiltration Y).space m, HC j t.val ∧
        (d.heightFiltration Y).term m t =
          (d.heightFiltration Y).component m (r.equiv.symm w) := by
    have h : grRes he (v.equiv.symm (faceIncl d J w)) = r.equiv.symm w := by
      apply r.equiv.injective
      rw [AlgEquiv.apply_symm_apply]
      change (r.equiv.toAlgHom.comp (grRes he)) _ = _
      rw [a.square,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply,faceProj_faceIncl]
    have hd : d.degreePart j (faceIncl d J w) := (faceIncl_degree d J j w).mpr hw
    obtain ⟨x,hx,hv⟩ := (D.induced _ _).mp hd m
    refine ⟨⟨f x.val,he.map_W x.property⟩,hdeg j x.val hx,?_⟩
    rw [← h,← grRes_term he m x,hv,grRes_component]
    rfl
  let E := associated_of_forward (d.heightFiltration Y) r.equiv.symm r.bottom
    (faceDegreeGrading d J) M hp hf
  have h := E.induced q (r.equiv z)
  rw [show E.equiv (r.equiv z) = z from r.equiv.symm_apply_apply z] at h
  refine h.trans ?_
  constructor
  · intro hw m
    obtain ⟨t,ht,ht'⟩ := hw m
    exact ⟨t.val,t.property,ht,ht'⟩
  intro hw m
  obtain ⟨t,ht,ht',ht''⟩ := hw m
  exact ⟨⟨t,ht⟩,ht',ht''⟩


end PhaseTwo.Rep
