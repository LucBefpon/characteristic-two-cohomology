import PhaseTwo.HeightKernelSpace

/-! # Strict restriction on each height stage over an algebraically closed field -/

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
open CharTwo.ExtensionA204.OrbitAndOrdinary LeviCheck
variable [CharP K 2] [Algebra.FiniteType K A]
variable [Algebra.FiniteType K B] [IsAlgClosed K]
open CharTwo.AstraSprint.Levi


theorem rational_strict (red : L.Reductive) {U : L.AlgebraAction C} {f : C →ₐ[K] D}
    (h : RationalRestriction d (L.separating_of_smooth red.smooth) U Y f) (m : ℤ) :
    (d.W U.rep m).map f.toLinearMap = d.W Y.rep m := by
  obtain ⟨J,_⟩ := h.kernel
  have he := (Representation.intertwines_points (L.separating_of_smooth red.smooth)
    U.rep Y.rep f.toLinearMap).mp ((Representation.intertwines_test _ _ _).mpr h.equivariant)
  exact strict_surjective red (fun g x => (he g x).symm) h.onto J m

theorem closed_strict (red : L.Reductive) {U : L.AlgebraAction C} {f : C →ₐ[K] D}
    {V : L.AlgebraAction (Untwist K C)} {Z : L.AlgebraAction (Untwist K D)}
    (h : RationalRestriction d (L.separating_of_smooth red.smooth) V Z (Untwist.extend f))
    (m : ℤ) (hs : d.W V.rep m = Untwist.sub ((half (height red U)).space m))
    (ht : d.W Z.rep m = Untwist.sub ((half (height red Y)).space m)) :
    ((half (height red U)).space m).map f.toLinearMap = (half (height red Y)).space m := by
  have he := rational_strict red h m
  rw [hs,ht] at he
  exact (untwist_image f).mp he

theorem closed_ext (redL : L.Reductive) (red : G.Reductive) (ι : L.Hom G)
    (hι : IsLevi ι) (d : F.Data) (m : ℤ) :
    ((half (height redL (G.extAction.alongHom ι))).space m).map ι.pullExt.toLinearMap =
      (half (height redL L.extAction)).space m := by
  refine closed_strict redL (theoremB_levi_rational redL red ι hι d).1 m ?_ ?_
  · exact height_along redL red.smooth ι ((G.extAction.frobenius_factor_iff red.smooth).mpr
      (G.extAction_frobenius red.smooth)) d m
  rw [half_space,height_closed redL _ d]
  exact FrobeniusAction.derived_height d redL.smooth m

theorem closed_tate (redL : L.Reductive) (red : G.Reductive) (ι : L.Hom G)
    (hι : IsLevi ι) (d : F.Data) (m : ℤ) :
    ((half (height redL (G.tateAction.alongHom ι))).space m).map ι.pullT.toLinearMap =
      (half (height redL L.tateAction)).space m := by
  refine closed_strict redL (theoremB_levi_rational redL red ι hι d).2 m ?_ ?_
  · exact height_along redL red.smooth ι (G.tate_factors red.smooth) d m
  rw [half_space,height_closed redL _ d]
  exact FrobeniusAction.tate_height d redL.smooth m


end
end PhaseTwo.HeightKernel
