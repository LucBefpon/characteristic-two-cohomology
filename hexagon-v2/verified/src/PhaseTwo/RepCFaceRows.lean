import PhaseTwo.RepCFaceAction

/-!
# Height filtration on the surviving face

The coaction induced on the associated graded intertwines the comparison
for every choice of rows. Restriction is functorial for these coactions.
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

structure RationalHeight (d : F.Data) (Y : G.AlgebraAction C)
    (P : G.AlgebraAction (d.GrW Y)) : Prop where
  induced : (d.heightFiltration Y).Induced Y P
  stages : ∀ m, ∃ V : G.Representation ((d.heightFiltration Y).space m),
    Representation.TestMap V Y.rep ((d.heightFiltration Y).space m).subtype ∧
    Representation.TestMap V P.rep ((d.heightFiltration Y).term m)

variable {P : G.AlgebraAction (d.GrW Y)} {Q : G.AlgebraAction (d.GrW X)}
    {Z : G.AlgebraAction (cartanFace d J)}

theorem rational_height (hP : (d.heightFiltration Y).Induced Y P) :
    RationalHeight d Y P := by
  refine ⟨hP,fun m => ?_⟩
  obtain ⟨V,hi,ht⟩ := HeightIso.term hP m
  exact ⟨V,(Representation.intertwines_test _ _ _).mp hi,(Representation.intertwines_test _ _ _).mp ht⟩

theorem rational_height_exists (sep : G.separating) (d : F.Data) (Y : G.AlgebraAction C) :
    ∃ P : G.AlgebraAction (d.GrW Y), RationalHeight d Y P := by
  obtain ⟨P,hP⟩ := (d.heightFiltration Y).induced_exists Y sep
    (fun _ _ hx u => d.W_rational Y.rep sep hx u)
  exact ⟨P,rational_height hP⟩

theorem height_act (hP : RationalHeight d Y P) (g : G.Point K) (m : ℤ)
    (x : (d.heightFiltration Y).space m) :
    P.act g ((d.heightFiltration Y).term m x) =
      d.leading Y m (Y.act g x.val) (d.W_act Y x.property g) := by
  obtain ⟨_,hx⟩ := hP.induced m x (Dual.ofLin G g.eval.toLinearMap)
  rw [P.act_apply,hx]
  apply congrArg ((d.heightFiltration Y).term m)
  exact Subtype.ext (Y.act_apply g _).symm

theorem rational_rows (sep : G.separating) (r : Rows d J Y)
    (hP : RationalHeight d Y P) (hZ : FaceTranslates d J Z) :
    RationalArrow P Z r.equiv.toAlgHom := by
  apply rational_arrow_ground sep
  intro g z
  induction z using (d.heightFiltration Y).induction with
  | zero => rw [map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | hom m x =>
    rw [height_act hP]
    apply Indexed.ext
    intro i
    exact funext fun y => (r.action m _ x.property g i y).trans (hZ g _ i y).symm

theorem rational_gr_res (sep : G.separating) (he : PointEquivariant X Y f)
    (hQ : RationalHeight d X Q) (hP : RationalHeight d Y P) :
    RationalArrow Q P (grRes he) := by
  have hf : X.Equivariant Y f := (rational_arrow_ground (X := X) (Y := Y) (f := f) sep he).equivariant
  apply rational_arrow
  apply AlgebraAction.equivariant_action.mpr
  intro u z
  induction z using (d.heightFiltration X).induction with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | hom m x =>
    obtain ⟨_,hv⟩ := hQ.induced m x u
    obtain ⟨_,hw⟩ := hP.induced m ⟨f x.val,he.map_W x.property⟩ u
    rw [grRes_term,hw,hv,grRes_term]
    exact congrArg ((d.heightFiltration Y).term m) (Subtype.ext (hf.on_rep u x.val))

theorem whole_projection (he : PointEquivariant X Y f) {hJ : J ⊆ d.roots}
    {v : d.HeightIso X} {r : Rows d J Y}
    (h : ∀ (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m),
      r.equiv (d.leading Y m (f x) (he.map_W hx)) =
        faceProj d J hJ (v.equiv (d.leading X m x hx))) :
    r.equiv.toAlgHom.comp (grRes he) = (faceProj d J hJ).comp v.equiv.toAlgHom := by
  apply AlgHom.ext
  intro z
  induction z using (d.heightFiltration X).induction with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | hom m x =>
    rw [AlgHom.comp_apply,grRes_term]
    exact h m x.val x.property


end PhaseTwo.Rep
