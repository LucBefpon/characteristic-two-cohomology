import PhaseTwo.HeightLeviRoot

/-! # Absolute height and the exact height lost under a Levi inclusion -/

namespace PhaseTwo.HeightLevi
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

/-- Sum over the positive roots of the absolute coroot pairings. -/
def absolute (d : F.Data) (x : F.P) : ℤ :=
  ∑ a ∈ d.roots, |Lattice.pair x (d.coroot a)|

theorem le_absolute (d : F.Data) (x : F.P) : d.height x ≤ absolute d x := by
  rw [Data.height_sum]
  exact Finset.sum_le_sum fun _ _ => le_abs_self _

theorem absolute_eq_iff (d : F.Data) (x : F.P) : absolute d x = d.height x ↔ d.Dominant x := by
  rw [Data.height_sum,absolute,← sub_eq_zero,← Finset.sum_sub_distrib,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sub_nonneg.mpr (le_abs_self _))]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    sub_eq_zero.trans abs_eq_self

/-- Ambient positive roots not contributed up to sign by any Levi root. -/
def outside (d : F.Data) (u : P.Data) (e : F.P ≃ₗ[ℤ] P.P) : Finset P.P :=
  u.roots \ d.roots.image (imageRoot u e)


variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

variable (redH : H.Reductive) (redG : G.Reductive) (hi : ι.ClosedImmersion) (h : Matches ι e)
    (d : F.Data) (u : P.Data)

include redH redG hi h

theorem absolute_split (x : F.P) :
    absolute u (e x) =
      absolute d x + ∑ b ∈ outside d u e, |Lattice.pair (e x) (u.coroot b)| := by
  have hs : d.roots.image (imageRoot u e) ⊆ u.roots := by
    rintro _ hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact image_mem redG hi h d u ha
  rw [absolute,← Finset.sum_sdiff hs,add_comm,Finset.sum_image
    (image_injective d u (d.index_geometry redH).1.signed)]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ ha => abs_pair redG hi h d u ha x)

theorem absolute_le (x : F.P) : absolute d x ≤ absolute u (e x) := by
  rw [absolute_split redH redG hi h d u]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem absolute_equal (x : F.P) : absolute d x = absolute u (e x) ↔
    ∀ b ∈ outside d u e, Lattice.pair (e x) (u.coroot b) = 0 := by
  rw [absolute_split redH redG hi h d u,eq_comm,add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)]
  exact forall_congr' fun _ => forall_congr' fun _ => abs_eq_zero

theorem height_equal (x : F.P) : d.height x = absolute u (e x) ↔
    d.Dominant x ∧ ∀ b ∈ outside d u e, Lattice.pair (e x) (u.coroot b) = 0 := by
  have h₁ := le_absolute d x
  have h₂ := absolute_le redH redG hi h d u x
  rw [← absolute_eq_iff,← absolute_equal redH redG hi h d u]
  omega

end
end PhaseTwo.HeightLevi
