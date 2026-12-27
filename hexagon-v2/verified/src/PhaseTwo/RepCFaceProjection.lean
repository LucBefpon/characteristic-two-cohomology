import PhaseTwo.RepCFaceRows

/-!
# The commutative square of graded algebras on a face

Restriction is the projected action on coefficients. On the associated graded
the projection has a rational section obtained from extension by zero.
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

omit [Infinite K] in
theorem RationalArrow.coaction (h : RationalArrow X Y f) (z : B) :
    Y.ρ (f z) = Algebra.TensorProduct.map f (AlgHom.id K A) (X.ρ z) :=
  (AlgebraAction.equivariant_iff.mp h.equivariant) z

omit [Infinite K] in
theorem RationalArrow.comp {D : Type} [CommRing D] [Algebra K D]
    {W : G.AlgebraAction D} {g : C →ₐ[K] D} (k : RationalArrow Y W g) (h : RationalArrow X Y f) :
    RationalArrow X W (g.comp f) := by
  apply rational_arrow
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  exact (AlgebraAction.Equivariant.on_rep k.equivariant u (f x)).trans (congrArg g (AlgebraAction.Equivariant.on_rep h.equivariant u x))

omit [Infinite K] in
theorem RationalArrow.symm {e : B ≃ₐ[K] C} (h : RationalArrow X Y e.toAlgHom) :
    RationalArrow Y X e.symm.toAlgHom := by
  apply rational_arrow
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  apply e.injective
  change e (X.rep.action u (e.symm x)) = e (e.symm (Y.rep.action u x))
  rw [AlgEquiv.apply_symm_apply,← show Y.rep.action u (e (e.symm x)) =
    e (X.rep.action u (e.symm x)) from AlgebraAction.Equivariant.on_rep h.equivariant _ _,AlgEquiv.apply_symm_apply]

structure FaceRetract (sep : G.separating) (v : d.HeightIso X) (hJ : J ⊆ d.roots)
    (Q : G.AlgebraAction (d.GrW X)) (T : G.AlgebraAction d.Cartan)
    (Z : G.AlgebraAction (cartanFace d J)) : Prop where
  height : RationalHeight d X Q
  ambient : d.Translates T
  comparison : RationalArrow Q T v.equiv.toAlgHom
  face : RationalFace sep d J Z
  inclusion : RationalArrow Z T (faceIncl d J)
  projection : RationalArrow T Z (faceProj d J hJ)

theorem face_retract (sep : G.separating) (v : d.HeightIso X) (hJ : J ⊆ d.roots) :
    ∃ Q T Z, FaceRetract sep v hJ Q T Z := by
  obtain ⟨Q,T,hQ,hT,he⟩ := v.rational sep
  obtain ⟨Z,hZ,hi,hp⟩ := faceAction_of_cartan d J hJ sep hT
  exact ⟨Q,T,Z,rational_height hQ,hT,rational_arrow he,rational_face sep hZ,
    rational_arrow hi,rational_arrow hp⟩

structure FaceRestriction (v : d.HeightIso X) (hJ : J ⊆ d.roots)
    (Q : G.AlgebraAction (d.GrW X)) (Z : G.AlgebraAction (cartanFace d J))
    (he : PointEquivariant X Y f) (P : G.AlgebraAction (d.GrW Y)) (r : Rows d J Y) : Prop where
  restriction : RationalArrow X Y f
  height : RationalHeight d Y P
  comparison : RationalArrow P Z r.equiv.toAlgHom
  graded : RationalArrow Q P (grRes he)
  square : r.equiv.toAlgHom.comp (grRes he) = (faceProj d J hJ).comp v.equiv.toAlgHom

variable {sep : G.separating} {v : d.HeightIso X} {hJ : J ⊆ d.roots}
    {Q : G.AlgebraAction (d.GrW X)} {T : G.AlgebraAction d.Cartan}
    {Z : G.AlgebraAction (cartanFace d J)} {he : PointEquivariant X Y f}
    {P : G.AlgebraAction (d.GrW Y)} {r : Rows d J Y}

theorem graded_section (a : FaceRetract sep v hJ Q T Z) (b : FaceRestriction v hJ Q Z he P r) :
    ∃ s : d.GrW Y →ₐ[K] d.GrW X, RationalArrow P Q s ∧
      Function.RightInverse s (grRes he (d := d)) ∧
      v.equiv.toAlgHom.comp s = (faceIncl d J).comp r.equiv.toAlgHom := by
  let s := v.equiv.symm.toAlgHom.comp ((faceIncl d J).comp r.equiv.toAlgHom)
  have hl : v.equiv.toAlgHom.comp s = (faceIncl d J).comp r.equiv.toAlgHom := by
    apply AlgHom.ext
    intro z
    exact v.equiv.apply_symm_apply _
  refine ⟨s,a.comparison.symm.comp (a.inclusion.comp b.comparison),?_,hl⟩
  intro z
  apply r.equiv.injective
  change (r.equiv.toAlgHom.comp (grRes he)) (s z) = _
  rw [b.square,AlgHom.comp_apply]
  exact (congrArg (faceProj d J hJ) (AlgHom.congr_fun hl z)).trans
    (faceProj_faceIncl d J hJ (r.equiv z))

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [IsReduced C]

theorem face_restriction (red : G.Reductive) (a : FaceRetract sep v hJ Q T Z)
    (he : PointEquivariant X Y f) (u : d.UpperIso X)
    (h : HaboushPowerLift d X Y f) (hj : OppositionStable d J)
    (hf : ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ CharTwo.Extension.FaceData.face d J) :
    ∃ P r, FaceRestriction v hJ Q Z he P r := by
  obtain ⟨r,hr⟩ := rows red u v he h hj hf
  obtain ⟨P,hP⟩ := rational_height_exists sep d Y
  exact ⟨P,r,rational_arrow_ground sep he,hP,rational_rows sep r hP a.face.translates,
    rational_gr_res sep he a.height hP,whole_projection he hr⟩


end PhaseTwo.Rep
