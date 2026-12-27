import PhaseTwo.CReviewKernelActual

/-!
# Theorem C, rational good filtrations of the restriction kernels

The maps here act directly on the untwisted infinitesimal invariants.
The ambient case and both nested cases are height-strict.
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


structure StrictGood (sep : G.separating) (P : d.Λ → Prop)
    (X : G.AlgebraAction B) (Y : G.AlgebraAction C) (f : B →ₐ[K] C) : Prop where
  rational : RationalArrow X Y f
  strict : ∀ m : ℤ, (d.W X.rep m).map f.toLinearMap = d.W Y.rep m
  kernel : Good sep X P f

variable [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive} {x y : Null G}

theorem actual_pair (a : PairedIndex.{u} red d x J) :
    let sep := G.separating_of_smooth red.smooth
    let P := fun i : d.Λ => i.val ∉ FaceData.face d J
    StrictGood sep P (firstUntwist (G.coneAction red.smooth) red.smooth)
      (firstUntwist (lieAct red x) red.smooth) (lieMap red x) ∧
    StrictGood sep P (firstUntwist (G.involutionAction red.smooth) red.smooth)
      (firstUntwist (groupAction red x) red.smooth) (groupMap red x) := by
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  obtain ⟨v⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.height
  obtain ⟨hL,hG⟩ := ambient_pair a
  have l := quotient_points (f := (lieEval red).toAlgHom) (q := lieMap red x)
    (lieEval red).surjective (lie_eval_equiv red) (lieU_equiv red x) (lie_eval_map red x)
  have g := quotient_points (f := (groupEval red).toAlgHom) (q := groupMap red x)
    (groupEval red).surjective (group_eval_equiv red) (groupU_equiv red x) (group_eval_map red x)
  refine ⟨⟨rational_arrow_ground (G.separating_of_smooth red.smooth) l,
    strict_factor (lie_eval_equiv red) l (a.lie.projection u v).strict_W (lie_eval_map red x),?_⟩,
    ⟨rational_arrow_ground (G.separating_of_smooth red.smooth) g,
    strict_factor (group_eval_equiv red) g (a.group.projection u v).strict_W (group_eval_map red x),?_⟩⟩
  · exact hL.transfer (lie_eval_equiv red) (lie_eval_map red x)
  · exact hG.transfer (group_eval_equiv red) (group_eval_map red x)

theorem theoremC_kernels (red : G.Reductive) (d : F.Data) (h : coneIdeal x ≤ coneIdeal y) :
    let sep := G.separating_of_smooth red.smooth
    let XL := firstUntwist (lieAct red x) red.smooth
    let XG := firstUntwist (groupAction red x) red.smooth
    let YL := firstUntwist (lieAct red y) red.smooth
    let YG := firstUntwist (groupAction red y) red.smooth
    ∃ J L, PairedIndex.{u} red d x J ∧ PairedIndex.{u} red d y L ∧ J ⊆ L ∧
      StrictGood sep (fun i : d.Λ => i.val ∉ FaceData.face d J)
        (firstUntwist (G.coneAction red.smooth) red.smooth) XL (lieMap red x) ∧
      StrictGood sep (fun i : d.Λ => i.val ∉ FaceData.face d J)
        (firstUntwist (G.involutionAction red.smooth) red.smooth) XG (groupMap red x) ∧
      StrictGood sep (difference d J L) XL YL (mapU (lieRestriction red h)) ∧
      StrictGood sep (difference d J L) XG YG (mapU (groupRestriction red h)) := by
  obtain ⟨J,a,_⟩ := index_unique.{u} red d x
  obtain ⟨L,b,_⟩ := index_unique.{u} red d y
  obtain ⟨hl,hg⟩ := actual_pair a
  obtain ⟨l,g,ls,gs⟩ := nested_pair h a b
  let sep := G.separating_of_smooth red.smooth
  exact ⟨J,L,a,b,(interval_order a.stable b.stable a.lie b.lie).1.mp h,hl,hg,
    ⟨rational_arrow_ground sep (lie_nested red h),ls,l⟩,
    ⟨rational_arrow_ground sep (group_nested red h),gs,g⟩⟩

end PhaseTwo.CReview.Kernel
end
