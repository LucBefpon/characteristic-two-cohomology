import PhaseTwo.HeightImage
import PhaseTwo.HeightKernelLabel

/-! # Equality of the cascade degrees on matching Cartan labels -/

namespace PhaseTwo.HeightBigraded
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi _root_.PhaseTwo.HeightImage
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}


variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redH : H.Reductive) (redG : G.Reductive) (hι : IsLevi ι)
    {d : F.Data} {u : P.Data} (hs : Standard ι e d u)

include redH redG hι hs

/-- Nonvanishing on the highest line compares the cascade degrees. This
does not require the two cascades to be compatible sets of roots. -/
theorem matched_degree (i : d.Λ) (j : u.Λ) (he : e i.val = j.val) :
    d.degree i.val = u.degree j.val := by
  obtain ⟨x,hw,hn⟩ := ext_nonzero redH redG hι hs.torus i j he
  let p := u.orderSectionData redG
  have hh := (u.split (G.extUntwist redG.smooth).rep).proj_highest
    ((p.parameters.contracts p.positive).rational _).1 x.property (i := j.val) rfl
  rw [(u.split _).proj_same hw] at hh
  let q := (u.degree j.val).toNat
  have hq : u.degree j.val = q := (Int.toNat_of_nonneg (u.degree_nonneg j)).symm
  have hx := HeightKernel.highest_homogeneous redG u hh hq
  let f := (Untwist.extend ι.pullExt).toLinearMap
  have hf := over_points (ext_over redH redG ι)
  have hy : d.weights.Highest (H.extUntwist redH.smooth).rep.onPoints i.val (f x.val) := by
    constructor
    · apply HeightLevi.weight (f := f) hf hs.torus d u
      rwa [he]
    intro g hg
    exact (hf g x.val).trans (congrArg f (hh.2 _ (hs.upper redH redG hg)))
  exact (d.ext_highest_labels redH (ABDegree.restriction ι q ⟨x.val,hx⟩).property hn hy).2.1.trans
    hq.symm

theorem retained_degree (i : d.Λ) (hr : Retained d u e i.val) :
    ∃ j : u.Λ, e i.val = j.val ∧ d.height i.val = u.height j.val ∧
      d.degree i.val = u.degree j.val := by
  obtain ⟨j,he,hh⟩ := hs.label redH redG hι.1 i hr
  exact ⟨j,he,hh,matched_degree redH redG hι hs i j he⟩

end
end PhaseTwo.HeightBigraded
