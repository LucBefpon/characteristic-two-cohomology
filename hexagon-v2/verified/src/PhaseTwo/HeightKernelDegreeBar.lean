import PhaseTwo.HeightKernelDegreeKernel

/-! # Degreewise good filtrations and multiplicities in the bar presentation -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightField
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {L : AffineGroup K A} {G : AffineGroup K B}
    {X : G.AlgebraAction C} {Y : L.AlgebraAction D} {ι : L.Hom G}
    {F : L.Flag} {d : F.Data}
open CharTwo.AstraSprint.Levi
open scoped TensorProduct
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redL : L.Reductive) (ι : L.Hom G)
    {E : Type} [Field E] [Algebra K E] [CharP E 2]
open CharTwo.ExtensionA204.OrbitAndOrdinary LeviCheck _root_.PhaseTwo.ABDegree
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
variable [IsAlgClosed K] (red : G.Reductive) (hι : IsLevi ι) (d : F.Data)


abbrev barDegreeKernel (q : ℕ) :=
  Untwist.sub (G.Hq q) ⊓ LinearMap.ker (Untwist.extend ι.pullH).toLinearMap

omit [Algebra.FiniteType K A] in
theorem bar_action (g : L.Point K) (x : Untwist K G.H) :
    (Untwist.equiv G.barExt).toLinearMap (((G.cupUntwist red.smooth).alongHom ι).rep.onPoints g x) =
      ((G.extUntwist red.smooth).alongHom ι).rep.onPoints g ((Untwist.equiv G.barExt).toLinearMap x) := by
  have h : (G.cupUntwist red.smooth).Equivariant (G.extUntwist red.smooth)
      (Untwist.equiv G.barExt).toAlgHom := (G.untwistBar red.smooth).backward
  rw [AlgebraAction.act_rep,AlgebraAction.act_rep,Refine.along_act,Refine.along_act]
  exact (AlgebraAction.Equivariant.on_act h _ _).symm

omit [IsAlgClosed K] in
theorem bar_kernel_comap (q : ℕ) :
    (extDegreeKernel ι q).comap (Untwist.equiv G.barExt).toLinearMap = barDegreeKernel ι q := by
  apply Submodule.ext
  intro x
  change (G.barExt x.val ∈ G.FirstExtq q ∧ ι.pullExt (G.barExt x.val) = 0) ↔
    (x.val ∈ G.Hq q ∧ ι.pullH x.val = 0)
  rw [G.barExt_mem_iff,ι.pullExt_barExt,map_eq_zero_iff _ L.barExt.injective]

include hι

theorem bar_kernel_finiteGood (q : ℕ) :
    FiniteGood d ((G.cupUntwist red.smooth).alongHom ι).rep (barDegreeKernel ι q)
      (L.separating_of_smooth redL.smooth) := by
  obtain ⟨J,_,_,n,hn⟩ := ext_kernel_finiteGood redL ι red hι d q
  have h := stage_series J n
  rw [hn] at h
  rw [← bar_kernel_comap]
  exact (h.preimage (Untwist.equiv G.barExt).toLinearMap (Untwist.equiv G.barExt).injective
    (bar_action ι red) (fun x _ => (Untwist.equiv G.barExt).surjective x)).finiteGood redL

include redL in
theorem bar_kernel_count (q : ℕ) (μ : F.P) :
    multiplicity d ((G.cupUntwist red.smooth).alongHom ι).rep (barDegreeKernel ι q) μ =
      kernelCount ι red d q μ := by
  have e := multiplicity_image (bar_action ι red) (Untwist.equiv G.barExt).injective d
    (barDegreeKernel ι q) μ
  rw [← bar_kernel_comap,Submodule.map_comap_eq_of_surjective
    (show Function.Surjective (Untwist.equiv G.barExt).toLinearMap from
      (Untwist.equiv G.barExt).surjective)] at e
  rw [bar_kernel_comap] at e
  exact e.trans (ext_kernel_count redL ι red hι d q μ)


end
end PhaseTwo.HeightKernel
