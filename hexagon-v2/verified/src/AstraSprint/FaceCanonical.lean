import AstraSprint.FaceCartier
import ExtensionA204.FaceAndDoubleRees

/-!
# Canonical shifts on the finite-index algebra and its filtered deformations

Work with the internally graded associated comparison. To handle a small
positive canonical degree, first rescale the internal grading on both sides,
lift a symmetric free presentation, then undo the rescaling on local cohomology.
-/

namespace CharTwo.AstraSprint
noncomputable section
open Vertex Vertex.FRegular ExtensionA204.FaceAndDoubleRees
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LatticeCut

variable {K C R : Type} [Field K] [CommRing C] [CommRing R] [Algebra K C] [Algebra K R]
    {H : ℤ → C → Prop} {I : ℤ → R → Prop}

def rescaled (T : Transfer.Split K H I) (k : ℕ) :
    Transfer.Split K (rescalePart H k) (rescalePart I k) where
  lift := T.lift
  graded q x := by
    unfold rescalePart
    split
    · exact T.graded _ _
    · exact map_eq_zero_iff _ T.lift.injective
  proj := T.proj
  project {q x} hx i := by
    unfold rescalePart at hx ⊢
    split at hx <;> rename_i h
    · rw [ite_eq_left h]
      exact T.project hx i
    · rw [ite_eq_right h, hx, map_zero]
  orthogonal := T.orthogonal
  decompose := T.decompose
  leading := T.leading

/-- This trivial splitting lets the same theorem also treat C itself. -/
def trivialSplit (g : Regular.Grading (algebraMap K C) H) : Transfer.Split K H H where
  lift := LinearEquiv.refl K C
  graded _ _ := Iff.rfl
  proj i := if i = 0 then LinearMap.id else 0
  project {q x} hx i := by
    split
    · exact hx
    · simpa using g.homogeneous q 0
  orthogonal i j x := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, eq_comm]
  decompose x := ⟨{0}, by simp⟩
  leading {n m x y} hx hy i hi := by
    by_cases hn : n = 0
    · subst n
      by_cases hm : m = 0
      · subst m
        simp
        split <;> rfl
      · have he : y = 0 := by simpa [hm, eq_comm] using hy
        simp [he]
    · have he : x = 0 := by simpa [hn, eq_comm] using hx
      simp [he]

/-- A shifted exhaustive Cartier map determines the exact canonical shift
after filtered transfer. The case of shift zero and dimension zero is included. -/
theorem canonical_of_shift [IsDomain C] [IsDomain R] [IsAlgClosed K] [CharP K 2]
    [Algebra.FiniteType K C] (g : Regular.Grading (algebraMap K C) H)
    (l : Regular.Grading (algebraMap K R) I) (T : Transfer.Split K H I)
    (hc : Free.Connected K H) {f : C →+ C} (hf : Exhaustive f)
    {p : ℤ} (hs : Shift H p.toNat f) (hp : 0 ≤ p)
    {D : ℕ} (hd : ringKrullDim C = ↑D) (hz : p = 0 → D = 0) :
    ∃ e : Canonical.Omega l.indexed D p, Canonical.Generates e := by
  let k := D + 1
  have hk : 0 < k := Nat.succ_pos D
  obtain ⟨m, σ, hσ, r, hr⟩ := Free.system_exists g hc
  obtain ⟨hchain, N, hpair, hdeg⟩ := pairing_degree g hc hf hs hr
  have hcard : Fintype.card σ = D := by
    have h := hr.dimension
    rw [Nat.card_eq_fintype_card, hd] at h
    exact_mod_cast h.symm
  have htop : k * N ≤ (k * m - 1) * Fintype.card σ := by
    have hbound : D ≤ k * p.toNat := by
      by_cases h0 : p = 0
      · exact (hz h0).le.trans (Nat.zero_le _)
      · exact (Nat.le_succ D).trans (Nat.le_mul_of_pos_right k (by omega))
    have hd' : k * m * Fintype.card σ = k * p.toNat + k * N := by
      rw [mul_assoc, hdeg, mul_add]
    rw [Nat.sub_mul, one_mul]
    omega
  have hrk : ∀ i : σ, rescalePart H k ((k * m : ℕ) : ℤ) (r i) := by
    intro i
    unfold rescalePart
    rw [Nat.cast_mul, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ (by omega)]
    exact hr.degree i
  let := hr.finite_residue
  let gk := rescaleGrading g k hk
  let lk := rescaleGrading l k hk
  obtain ⟨B, hB, w, a, P, b, τ, hwb, hsym⟩ := Free.presentation_of_pairing_at gk
    (Nat.mul_pos hk hr.pos) hrk hchain (rescale_pairingAt hpair k hk) htop
  obtain ⟨u, v, Q⟩ := (rescaled T k).presentation gk lk P
  have hs' : (w b : ℤ) + (k : ℤ) * p = ((k * m : ℕ) : ℤ) * Fintype.card σ := by
    rw [hwb]
    have h : ((m * Fintype.card σ : ℕ) : ℤ) = ((p.toNat + N : ℕ) : ℤ) :=
      congrArg (Nat.cast : ℕ → ℤ) hdeg
    push_cast at h ⊢
    rw [Int.toNat_of_nonneg hp] at h
    rw [mul_assoc, h, mul_add, add_comm]
  have hcan := Vertex.Duality.canonical (U := lk.indexed) Q lk hsym hs'
  rw [hcard, rescaleGrading_indexed_eq] at hcan
  exact exists_canonical_of_rescaled l.indexed hk hcan

end LatticeCut

namespace FaceRegular
open AffineGroup AffineGroup.Flag AffineGroup.Flag.Data Extension.FaceData Extension.FaceCartan

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)
    (L : AddSubgroup F.P)

def gradingChoice (H : ℤ → sections d J L → Prop) (p : ℤ) : Prop :=
  (H = heightPart d J L ∧ p = d.height (deltaFace d J)) ∨
  (H = degreePart d J L ∧ p = d.degree (deltaFace d J))

theorem shifted {R : Type} [CommRing R] [Algebra K R] [IsDomain R]
    {I : ℤ → R → Prop} {H : ℤ → sections d J L → Prop} {p : ℤ}
    (red : G.Reductive) (hJ : OppositionStable d J)
    (hL : LatticeCut.finiteIndex (face d J) L) (hLδ : deltaFace d J ∈ L)
    (hchoice : gradingChoice d J L H p) (l : Regular.Grading (algebraMap K R) I)
    (T : Transfer.Split K H I) :
    ∃ e : Canonical.Omega l.indexed (D_J d J) p, Canonical.Generates e := by
  obtain ⟨hdom, hft, _, _, hd⟩ := sections_regular d J L red hJ hL
  obtain ⟨_, hf, hh, hg⟩ := sections_exhaustive d J L red hJ hLδ
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let t := rank.ordinary red hr
  have h : t.parameters.RootSpaces := rank.ordinary_spaces red hr
  have hb := D_J_le_height_deltaFace d J h.support hr t.opposes hJ
  let δ : face d J := ⟨deltaFace d J, (deltaFace_mem_face h.support hr t.opposes hJ).1⟩
  rcases hchoice with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact LatticeCut.canonical_of_shift (heightGrading d J L) l T
      (height_connected d J L red) hf hh (d.height_nonneg (faceToΛ d J δ)) hd (by omega)
  · refine LatticeCut.canonical_of_shift (degreeGrading d J L) l T
      (degree_connected d J L red) hf hg (d.degree_nonneg (faceToΛ d J δ)) hd ?_
    intro hzero
    obtain ⟨_, _, he, _, _⟩ := d.cartan_inputs red
    have hz : faceToΛ d J δ = 0 := he.degree_eq_zero.mp hzero
    have hδ : deltaFace d J = 0 := congrArg Subtype.val hz
    rw [hδ, d.height_zero] at hb
    omega

/-- Both internal canonical generators, unconditionally on the finite-index
section algebra. No comparison with an action on the generator is asserted here. -/
theorem sections_canonical (red : G.Reductive) (hJ : OppositionStable d J)
    (hL : LatticeCut.finiteIndex (face d J) L) (hLδ : deltaFace d J ∈ L) :
    (∃ e : Canonical.Omega (heightGrading d J L).indexed (D_J d J) (d.height (deltaFace d J)),
      Canonical.Generates e) ∧
    (∃ e : Canonical.Omega (degreeGrading d J L).indexed (D_J d J) (d.degree (deltaFace d J)),
      Canonical.Generates e) := by
  let := (sections_regular d J L red hJ hL).1
  exact ⟨shifted d J L red hJ hL hLδ (.inl ⟨rfl, rfl⟩) (heightGrading d J L)
      (LatticeCut.trivialSplit (heightGrading d J L)),
    shifted d J L red hJ hL hLδ (.inr ⟨rfl, rfl⟩) (degreeGrading d J L)
      (LatticeCut.trivialSplit (degreeGrading d J L))⟩

/-- A graded comparison on the filtration quotients suffices. No lifts
or free presentation of the filtered algebra are supplied as inputs. -/
theorem filtered_canonical {R : Type} [CommRing R] [Algebra K R] {W : Increasing K R}
    {I : ℤ → R → Prop} {H : ℤ → sections d J L → Prop} {p : ℤ}
    (red : G.Reductive) (hJ : OppositionStable d J)
    (hL : LatticeCut.finiteIndex (face d J) L) (hLδ : deltaFace d J ∈ L)
    (hchoice : gradingChoice d J L H p) (l : Regular.Grading (algebraMap K R) I)
    (E : Transfer.Associated K W H I) :
    ∃ e : Canonical.Omega l.indexed (D_J d J) p, Canonical.Generates e := by
  let := (sections_regular d J L red hJ hL).1
  let := Transfer.Associated.domain (C := ↥(sections d J L)) E.equiv E.bottom
  rcases hchoice with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact shifted d J L red hJ hL hLδ (.inl ⟨rfl, rfl⟩) l (E.split (heightGrading d J L) l)
  · exact shifted d J L red hJ hL hLδ (.inr ⟨rfl, rfl⟩) l (E.split (degreeGrading d J L) l)

end FaceRegular
end
end CharTwo.AstraSprint

#print axioms CharTwo.AstraSprint.LatticeCut.canonical_of_shift
#print axioms CharTwo.AstraSprint.FaceRegular.sections_canonical
#print axioms CharTwo.AstraSprint.FaceRegular.filtered_canonical
