import PhaseTwo.RepCFaceProjection

/-!
# Functoriality on nested faces

Whenever two orbit restrictions factor, the comparison between their height
gradeds is extension by zero followed by projection onto the smaller face.
In particular the matched pair has identical height rows.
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

open CharTwo.Extension

variable {D : Type} [CommRing D] [Algebra K D] {W : G.AlgebraAction D}
    {g : B →ₐ[K] D} {q : C →ₐ[K] D} {L : Finset F.P}

theorem face_le_of_factor (u : d.UpperIso X)
    (hf : ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ FaceData.face d J)
    (hg : ∀ i : d.Λ, i ∈ survivingWeights u g ↔ i.val ∈ FaceData.face d L)
    (hq : ∀ b, q (f b) = g b) : FaceData.face d L ≤ FaceData.face d J := by
  intro i hi
  let a := faceToΛ d L ⟨i,hi⟩
  apply (hf a).mp
  have h : g (highestVec u a).val ≠ 0 := (hg a).mpr hi
  intro hz
  exact h (by rw [← hq,hz,map_zero])

omit [Infinite K] in
theorem quotient_points (hf : Function.Surjective f)
    (he : PointEquivariant X Y f) (hk : PointEquivariant X W g)
    (hq : ∀ b, q (f b) = g b) : PointEquivariant Y W q := by
  intro t x
  obtain ⟨b,rfl⟩ := hf x
  rw [← he,hq,hq,hk]

theorem graded_change (d : F.Data) (he : PointEquivariant X Y f)
    (hk : PointEquivariant X W g) (hq : PointEquivariant Y W q)
    (ht : ∀ b, q (f b) = g b) :
    (grRes (d := d) hq).comp (grRes he) = grRes hk := by
  apply AlgHom.ext
  intro z
  induction z using (d.heightFiltration X).induction with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | hom m x =>
    rw [AlgHom.comp_apply,grRes_term,grRes_term,grRes_term]
    exact congrArg ((d.heightFiltration W).term m) (Subtype.ext (ht x.val))

variable {sep : G.separating} {v : d.HeightIso X} {hJ : J ⊆ d.roots} {hL : L ⊆ d.roots}
    {Q Q' : G.AlgebraAction (d.GrW X)} {T : G.AlgebraAction d.Cartan}
    {Z : G.AlgebraAction (cartanFace d J)} {Z' : G.AlgebraAction (cartanFace d L)}
    {he : PointEquivariant X Y f} {hk : PointEquivariant X W g}
    {P : G.AlgebraAction (d.GrW Y)} {r : Rows d J Y}
    {P' : G.AlgebraAction (d.GrW W)} {s : Rows d L W}

theorem face_change (a : FaceRetract sep v hJ Q T Z)
    (b : FaceRestriction v hJ Q Z he P r) (c : FaceRestriction v hL Q' Z' hk P' s)
    (hq : PointEquivariant Y W q) (ht : ∀ v, q (f v) = g v) :
    RationalArrow P P' (grRes hq) ∧ RationalArrow Z Z' ((faceProj d L hL).comp (faceIncl d J)) ∧
    s.equiv.toAlgHom.comp (grRes hq) =
      ((faceProj d L hL).comp (faceIncl d J)).comp r.equiv.toAlgHom := by
  obtain ⟨l,_,hl,hl'⟩ := graded_section a b
  have hr := rational_gr_res sep hq b.height c.height
  have h (z : d.GrW Y) : s.equiv (grRes hq z) =
      faceProj d L hL (faceIncl d J (r.equiv z)) := by
    calc
      _ = s.equiv (grRes hk (l z)) := by
        rw [← graded_change d he hk hq ht,AlgHom.comp_apply,hl]
      _ = faceProj d L hL (v.equiv (l z)) := AlgHom.congr_fun c.square (l z)
      _ = _ := congrArg (faceProj d L hL) (AlgHom.congr_fun hl' z)
  refine ⟨hr,?_,AlgHom.ext h⟩
  have heq : (faceProj d L hL).comp (faceIncl d J) =
      s.equiv.toAlgHom.comp ((grRes hq).comp r.equiv.symm.toAlgHom) := by
    apply AlgHom.ext
    intro z
    exact ((h (r.equiv.symm z)).trans (congrArg
      (fun x => faceProj d L hL (faceIncl d J x)) (r.equiv.apply_symm_apply z))).symm
  rw [heq]
  exact c.comparison.comp (hr.comp b.comparison.symm)

theorem graded_partner {Z' : G.AlgebraAction (cartanFace d J)} {s : Rows d J W}
    (a : FaceRetract sep v hJ Q T Z) (b : FaceRestriction v hJ Q Z he P r)
    (c : FaceRestriction v hJ Q' Z' hk P' s)
    (hq : PointEquivariant Y W q) (ht : ∀ v, q (f v) = g v) :
    RationalArrow P P' (grRes hq) ∧ grRes hq = (r.equiv.trans s.equiv.symm).toAlgHom := by
  obtain ⟨hm,_,h⟩ := face_change a b c hq ht
  refine ⟨hm,AlgHom.ext fun z => s.equiv.injective ?_⟩
  change (s.equiv.toAlgHom.comp (grRes hq)) z = s.equiv (s.equiv.symm (r.equiv z))
  rw [h,AlgHom.comp_apply,AlgHom.comp_apply,faceProj_faceIncl,AlgEquiv.apply_symm_apply]
  rfl


end PhaseTwo.Rep
