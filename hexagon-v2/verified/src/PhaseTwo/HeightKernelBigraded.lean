import PhaseTwo.HeightKernelRestriction
import PhaseTwo.HeightCohomology
import PhaseTwo.ABDimensionForms
import PhaseTwo.ABDegreeCohomology

/-! # Strict restriction at fixed cohomological degree and height over the ground field -/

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
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
open _root_.PhaseTwo.CohomologyHeight _root_.PhaseTwo.ABReview
variable (red : G.Reductive) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))


abbrev extPart (q : ℕ) (m : ℤ) :=
  G.FirstExtq q ⊓ (half (height redL (G.extAction.alongHom ι))).space m

abbrev barPart (q : ℕ) (m : ℤ) :=
  G.Hq q ⊓ (half (height redL (G.cupAction.alongHom ι))).space m

abbrev tatePart (q : ℕ) (m : ℤ) :=
  tatePiece red q ⊓ (half (height redL (G.tateAction.alongHom ι))).space m

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem intertwines_along {X : G.AlgebraAction C} {Y : G.AlgebraAction D} {f : C →ₗ[K] D}
    (hf : X.rep.Intertwines Y.rep f) :
    (X.alongHom ι).rep.Intertwines (Y.alongHom ι).rep f := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  rw [AlgebraAction.alongHom_action,AlgebraAction.alongHom_action]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp hf _ x

include red

theorem degree_height (q : ℕ) (m : ℤ) (x : G.FirstExt)
    (hx : x ∈ (half (height redL (G.extAction.alongHom ι))).space m) :
    (firstExtNatGrading G).proj q x ∈ (half (height redL (G.extAction.alongHom ι))).space m := by
  have he : G.extAction.rep.Intertwines G.extAction.rep ((firstExtNatGrading G).proj q) :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr fun u y => (proj_action red.smooth q u y).symm
  exact map_height redL (intertwines_along ι he) hx

theorem extPart_stable (q : ℕ) (m : ℤ) :
    (G.extAction.alongHom ι).rep.CoeffStable (extPart redL ι q m) := by
  intro u x hx
  refine ⟨?_,height_stable redL _ _ u _ hx.2⟩
  rw [AlgebraAction.alongHom_action]
  exact degree_action red.smooth hx.1 _

include hι in
theorem extPart_strict (q : ℕ) (m : ℤ) :
    (extPart redL ι q m).map ι.pullExt.toLinearMap = L.FirstExtq q ⊓ (H redL).space m := by
  have h := (strict_field redL ι red hι m).1
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨ι.pullExt_degree hx.1,h.le ⟨_,hx.2,rfl⟩⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.ge hy.2
  refine ⟨_,⟨extInternal_proj_mem_FirstExtq q x,degree_height redL ι red q m x hx⟩,?_⟩
  have hn : ι.pullExt ((firstExtNatGrading G).proj q x) =
      (firstExtNatGrading L).proj q (ι.pullExt x) :=
    ABDegree.pull_projector ι q (Untwist.of K _ x)
  exact hn.trans (proj_of_degree hy.1)


end
end PhaseTwo.HeightKernel
