import PhaseTwo.CReviewKernelHeight

/-!
# Good filtrations on both nested orbit restriction kernels
-/

noncomputable section
namespace PhaseTwo.CReview.Kernel

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Symbol
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep LeviCheck
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

universe u
variable {K A B C : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J L : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {f : B →ₐ[K] C}
    {P : d.Λ → Prop} {T U : Submodule K B}


theorem strict_factor {D : Type} [CommRing D] [Algebra K D] {Z : G.AlgebraAction D}
    {a : D →ₐ[K] B} {b : D →ₐ[K] C}
    (ha : PointEquivariant Z X a) (hf : PointEquivariant X Y f)
    (hb : ∀ m, (d.W Z.rep m).map b.toLinearMap = d.W Y.rep m)
    (he : ∀ x, f (a x) = b x) (m : ℤ) :
    (d.W X.rep m).map f.toLinearMap = d.W Y.rep m := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hf.map_W hx
  intro hy
  rw [← hb] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨a x,ha.map_W hx,he x⟩

variable [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive} {x y : Null G}

/-- The two ambient restrictions in their common cohomological presentation. -/
theorem ambient_pair (a : PairedIndex.{u} red d x J) :
    let sep := G.separating_of_smooth red.smooth
    let X := G.cupUntwist red.smooth
    let P := fun i : d.Λ => i.val ∉ FaceData.face d J
    Good sep X P (lieU red x) ∧ Good sep X P (groupU red x) := by
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  obtain ⟨v⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.height
  exact ⟨ambient _ (a.lie.projection u v) (a.lie.survives u),
    ambient _ (a.group.projection u v) (a.group.survives u)⟩

/-- The paired nested restrictions are height-strict. On each side the
allowed costandard factors are exactly the discarded part of the larger face. -/
theorem nested_pair (h : coneIdeal x ≤ coneIdeal y)
    (a : PairedIndex.{u} red d x J) (b : PairedIndex.{u} red d y L) :
    let sep := G.separating_of_smooth red.smooth
    let XL := firstUntwist (lieAct red x) red.smooth
    let XG := firstUntwist (groupAction red x) red.smooth
    let YL := firstUntwist (lieAct red y) red.smooth
    let YG := firstUntwist (groupAction red y) red.smooth
    let qL := mapU (lieRestriction red h)
    let qG := mapU (groupRestriction red h)
    Good sep XL (difference d J L) qL ∧ Good sep XG (difference d J L) qG ∧
    (∀ m, (d.W XL.rep m).map qL.toLinearMap = d.W YL.rep m) ∧
    (∀ m, (d.W XG.rep m).map qG.toLinearMap = d.W YG.rep m) := by
  obtain ⟨_,_,e,_⟩ := reductive_root_hypotheses d red
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  obtain ⟨v⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.height
  obtain ⟨A⟩ := paired_face_actions red x a.stable a.lie a.group u v
  obtain ⟨B⟩ := paired_face_actions red y b.stable b.lie b.group u v
  obtain ⟨_,_,_,l,g⟩ := nested_height h A B
  have hs := nested_face red h a.lie b.lie
  have L' : Change A.lieRows B.lieRows (mapU (lieRestriction red h)) :=
    ⟨hs,B.roots,lie_nested red h,
      strict_factor (lieU_equiv red x) (lie_nested red h)
        (b.lie.projection u v).strict_W (fun _ => rfl),l⟩
  have G' : Change A.groupRows B.groupRows (mapU (groupRestriction red h)) :=
    ⟨hs,B.roots,group_nested red h,
      strict_factor (groupU_equiv red x) (group_nested red h)
        (b.group.projection u v).strict_W (fun _ => rfl),g⟩
  exact ⟨nested_good _ L' e,nested_good _ G' e,L'.strict,G'.strict⟩

end PhaseTwo.CReview.Kernel
end
