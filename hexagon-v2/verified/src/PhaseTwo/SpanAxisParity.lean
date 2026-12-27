import PhaseTwo.SpanAxisSpan

/-! # Parity of the orthogonal projection and its toral differential -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable {B : Block d W} (S : Axes B)

theorem Axes.projection_corrects (hn : ¬ B.flat) (h : Compatible d W lam) :
    Corrects B lam (S.projection lam + S.projection lam) := by
  constructor
  · intro a hr hi
    rw [← signedCoroot_of_mem_roots d hr,add_pair,S.project hn h hi,two_mul,sub_self]
    exact dvd_zero _
  intro a hr ho
  have hh : Lattice.pair (S.projection lam) (d.coroot a) = 0 := by
    rw [← signedCoroot_of_mem_roots d hr,Axes.projection,sum_pair]
    apply Finset.sum_eq_zero
    intro i hi
    rw [smul_pair,Block.orthogonal_pair (S.short hi).1 ((d.mem_signedRoots _).mpr (.inl hr)) ho,
      mul_zero]
  rw [add_pair,hh,zero_add]

theorem Axes.total_even (hn : ¬ B.flat) (hs : ¬ B.sparse) (h : Compatible d W lam) :
    Even (∑ i ∈ S.basis, Axes.coeff (d := d) lam i) := by
  obtain ⟨a,ha⟩ := S.exists
  obtain ⟨b,hb,hba⟩ := Block.nonsparse hs (S.short ha)
  rw [same_pair B.sign (B.signed hb.1) (B.signed (S.short ha).1) (B.same_norm hb (S.short ha))] at hba
  have hod (i) (hi : i ∈ S.basis) : 2 ∣ Lattice.pair i (signedCoroot d b) - 1 := by
    by_cases he : i = a
    · rw [he,hba,sub_self]
      exact dvd_zero _
    have hh := B.orthogonal_sum hn (S.short hi) (S.short ha) (S.orth hi ha he)
    have hk := B.mixed_pair hb hh
    rw [add_pair,hba] at hk
    omega
  have hh : 2 ∣ Lattice.pair (S.projection lam) (signedCoroot d b) -
      ∑ i ∈ S.basis, Axes.coeff (d := d) lam i := by
    rw [Axes.projection,sum_pair,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i hi
    rw [smul_pair,← mul_sub_one]
    exact dvd_mul_of_dvd_right (hod _ hi) _
  rw [S.project hn h hb.1] at hh
  have he := Block.even_short h hb
  rw [even_iff_two_dvd] at he ⊢
  omega

variable {red : G.Reductive} (P : Packet red d x) {C : Block d (orbitSpan x.val)} {v : G.lie}

include P in
theorem AtVertex.projection (hv : AtVertex red x v F) (T : Axes C) (hn : ¬ C.flat)
    (h : Compatible d (orbitSpan x.val) lam) : F.T.dChar (T.projection lam) v = 0 := by
  let χ := F.T.differentialAt v hv.toral
  obtain ⟨a,ha⟩ := T.exists
  have hu (i) (hi : i ∈ T.basis) : χ i = χ a := by
    by_cases he : i = a
    · rw [he]
    have hh := AtVertex.long P hv (C.orthogonal_sum hn (T.short hi) (T.short ha) (T.orth hi ha he))
    rw [F.T.dChar_add hv.toral] at hh
    exact add_right_cancel (hh.trans (twice K _).symm)
  change χ (T.projection lam) = 0
  rw [Axes.projection,map_sum]
  have he : (∑ i ∈ T.basis, χ (Axes.coeff (d := d) lam i • i)) =
      (∑ i ∈ T.basis, Axes.coeff (d := d) lam i) • χ a := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi => by rw [map_zsmul,hu _ hi]
  rw [he]
  by_cases hs : C.sparse
  · have hk : χ a = 0 := AtVertex.short P hv hn hs (T.short ha)
    rw [hk,smul_zero]
  obtain ⟨m,hm⟩ := T.total_even hn hs h
  rw [hm,add_smul,twice K]

end
end PhaseTwo.Span
