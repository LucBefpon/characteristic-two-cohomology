import LeviCheck.Statements
import LeviCheck.Modules
import CharTwo.CentralInvariants

/-!
# Graded images and rationality of the actual restriction kernels
-/
namespace LeviCheck
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.ExtensionA204.SplittingUpgrades
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
  {L : AffineGroup K A} {G : AffineGroup K B} {F : L.Flag}

section
variable [IsAlgClosed K]

/-- Source filtration, equivariance, and good filtration of the kernel.
The same stages exhaust the actual kernel after every base change. -/
structure RationalRestriction (d : F.Data) (sep : L.separating)
    (X : L.AlgebraAction C) (Y : L.AlgebraAction D) (f : C →ₐ[K] D) : Prop where
  source : ∃ J : d.GoodFiltration X, J.Rational sep ∧ StrictStages ⊤ J.stage
  equivariant : Representation.TestMap X.rep Y.rep f.toLinearMap
  onto : Function.Surjective f
  kernel : ∃ J : GoodFiltrationSub d X.rep (LinearMap.ker f.toLinearMap),
    RationalSub J sep ∧ StrictStages (LinearMap.ker f.toLinearMap) J.stage ∧
    ∀ (R : Type) [CommRing R] [Algebra K R] (x : R ⊗[K] C),
      (∃ n, x ∈ SubStages.over J R n) ↔ x ∈ LinearMap.ker (f.toLinearMap.baseChange R)

theorem rational_restriction [CharP K 2] [Algebra.FiniteType K A] (d : F.Data) (red : L.Reductive)
    {X : G.AlgebraAction C} {Y : L.AlgebraAction D} {ι : L.Hom G} {f : C →ₐ[K] D}
    (h : Y.Over X ι f) (hs : Function.Surjective f)
    (src : Nonempty (d.GoodFiltration (X.alongHom ι)))
    (ker : Nonempty (GoodFiltrationSub d (X.alongHom ι).rep (LinearMap.ker f.toLinearMap))) :
    RationalRestriction d (L.separating_of_smooth red.smooth) (X.alongHom ι) Y f := by
  obtain ⟨J,hJ,_⟩ := strict_algebra red src.some
  obtain ⟨I,hI,_⟩ := strict_sub red ker.some
  refine ⟨⟨J,J.rational _,hJ⟩,?_,hs,⟨I,rational_sub _ _,hI,fun R _ _ => ?_⟩⟩
  · apply (Representation.intertwines_test _ _ _).mp
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro u x
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp h u x
  · exact SubStages.over_kernel R (f := f.toLinearMap) hs I

end

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

/-- The images in every individual cohomological degree and every
filtration ideal, over the ground field itself. -/
theorem theoremA_levi_images_field (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (q : ℕ) :
    (G.FirstExtq q).map ι.pullExt.toLinearMap = L.FirstExtq q ∧
    Ideal.map ι.pullT (G.F q) = L.F q := by
  obtain ⟨hs,_,hf⟩ := theoremA_levi_surjective_field redL redG ι hι
  constructor
  · refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (fun _ hx => ι.pullExt_degree hx)) ?_
    exact fun _ hy => levi_pullExt_graded_surj ι hs q hy
  · refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (fun _ hx => ι.pullT_mem hx)) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hf q y hy
    exact Ideal.mem_map_of_mem _ hx

/-- Inverse scalar twist retains the original underlying map, hence surjectivity. -/
theorem onto_untwist {f : C →ₐ[K] D} (hf : Function.Surjective f) :
    Function.Surjective (Untwist.extend f) := by
  intro y
  obtain ⟨x,hx⟩ := hf (Untwist.val y)
  exact ⟨Untwist.of K C x,congrArg (Untwist.of K D) hx⟩

/-- Both untwisted restrictions with their rational source and kernel
filtrations and test-algebra equivariance. -/
theorem theoremB_levi_rational [IsAlgClosed K] (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) (d : F.Data) :
    RationalRestriction d (L.separating_of_smooth redL.smooth)
      ((G.extUntwist redG.smooth).alongHom ι) (L.extUntwist redL.smooth) (Untwist.extend ι.pullExt) ∧
    RationalRestriction d (L.separating_of_smooth redL.smooth)
      ((G.tateUntwist redG.smooth).alongHom ι) (L.tateUntwist redL.smooth) (Untwist.extend ι.pullT) := by
  obtain ⟨he,ht,_⟩ := theoremA_levi_surjective redL redG ι hι
  obtain ⟨ke,kt⟩ := theoremB_levi_good_kernel redL redG ι hι d
  constructor
  · refine rational_restriction d redL ?_ (onto_untwist he)
      (leviGoodRestriction redL redG ι hι d) ke
    exact AlgebraAction.Over.untwist ι.ext_over redL.smooth redG.smooth
      ((L.extAction.frobenius_factor_iff redL.smooth).mpr (L.extAction_frobenius redL.smooth))
      ((G.extAction.frobenius_factor_iff redG.smooth).mpr (G.extAction_frobenius redG.smooth))
  · refine rational_restriction d redL ?_ (onto_untwist ht)
      (tateGoodRestriction redL redG ι hι d) kt
    exact AlgebraAction.Over.untwist ι.tate_over redL.smooth redG.smooth
      (L.tate_factors redL.smooth) (G.tate_factors redG.smooth)

end
end LeviCheck
