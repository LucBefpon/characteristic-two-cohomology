import AstraSprint.FaceCartier

/-!
# Filtered transfer for finite-index faces

The input is a specified associated graded isomorphism. The positive height
Rees algebra has a second filtration with associated graded C[z].
-/

namespace CharTwo.AstraSprint
noncomputable section
open Vertex Vertex.FRegular Vertex.Positive Extension.FaceCartan
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- The ungraded conclusions of Proposition 7.1. -/
def RingProperties (K R : Type) [Field K] [CommRing R] [Algebra K R] (D : ℕ) : Prop :=
  IsDomain R ∧ Algebra.FiniteType K R ∧ IsIntegrallyClosed R ∧
    StronglyFRegular R ∧ Gorenstein R ∧ ringKrullDim R = ↑D

namespace LatticeCut

variable {K C R : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] [IsDomain C] [Algebra.FiniteType K C]
    {D s : ℕ} {H H₂ : ℤ → C → Prop} {W : Increasing K R}

theorem properties_of_height (E : Transfer.Height K W H)
    (g : Regular.Grading (algebraMap K C) H) (hc : Free.Connected K H)
    (hp : Free.ResiduePairing K H) (hf : Strong C) (hd : ringKrullDim C = ↑D) :
    RingProperties K R D := by
  let := Transfer.Associated.domain E.equiv E.bottom
  let := finiteType_of_height E g hc
  let : CharP R 2 := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  have hs := E.strong g hc hp hf
  exact ⟨inferInstance, inferInstance, FamilyFields.strong_isIntegrallyClosed hs,
    StronglyFRegular.of_affine K hs, E.gorenstein_from_residue g hc hp, (E.dimension g hc).trans hd⟩

omit [Algebra.FiniteType K C] in
theorem bounded (g : Regular.Grading (algebraMap K C) H) (hc : Free.Connected K H)
    {f : C →+ C} (hf : Exhaustive f) (hs : Shift H s f) (hd : ringKrullDim C = ↑D)
    (hb : D ≤ s) : Free.BoundedPairing K H := by
  intro m σ _ _ r hr
  obtain ⟨hchain, N, hpair, hN⟩ := pairing_degree g hc hf hs hr
  have hcard : Fintype.card σ = D := by
    have h := hr.dimension
    rw [Nat.card_eq_fintype_card, hd] at h
    exact_mod_cast h.symm
  refine ⟨hchain, N, ?_, hpair⟩
  rw [Nat.sub_mul, one_mul]
  omega

theorem filtered_and_rees (E : Transfer.Height K W H)
    (g : Regular.Grading (algebraMap K C) H) (hc : Free.Connected K H)
    (g₂ : Regular.Grading (algebraMap K C) H₂) (hc₂ : Free.Connected K H₂)
    (h₂ : ∀ (q : ℤ) (x : C), H₂ (2 * q) x ↔ H q x)
    {f : C →+ C} (hf : Exhaustive f) (hp : Free.BoundedPairing K H)
    (hd : ringKrullDim C = ↑D) :
    RingProperties K R D ∧ RingProperties K W.rees (D + 1) := by
  have hr : Free.ResiduePairing K H := by
    intro m σ _ _ r h
    obtain ⟨hchain, N, _, hpair⟩ := hp m σ r h
    exact ⟨hchain, N, hpair⟩
  refine ⟨properties_of_height E g hc hr hf.strong hd, ?_⟩
  let : CharP C 2 := CharP.of_ringHom_of_ne_zero (algebraMap K C) 2 (by decide)
  obtain ⟨m, σ, B, hσ, hB, w, r, a, P, hw⟩ := Free.bounded_presentation g hc hp
  have Q := Adjoin.presentation g P
  have hc' := Adjoin.connected g₂ hc₂
  refine properties_of_height (reesFiltration_comparison E g₂ h₂) (Adjoin.grading g₂) hc'
    ?_ hf.polynomial ?_
  · apply Q.change_grading (Adjoin.grading g) (Adjoin.grading g₂)
      (Adjoin.shifts_symm P.pos hw) hc'
    exact Adjoin.no_constant g₂ (fun q x hq hx => by
      rw [g₂.on_pure ((h₂ q x).mpr hx) 0, ite_eq_right (by omega)]) P.pos P.parameter
  · obtain ⟨b, _, _⟩ := hw
    have hcard : Fintype.card σ = D := by
      have h := P.dimension b
      rw [hd] at h
      exact_mod_cast h.symm
    have hdim := Q.dimension (b, ⟨0, P.pos⟩)
    rwa [Fintype.card_option, hcard] at hdim

end LatticeCut

namespace FaceRegular
open AffineGroup AffineGroup.Flag AffineGroup.Flag.Data Extension.FaceData

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)
    (L : AddSubgroup F.P)

theorem height_bounded (red : G.Reductive) (hJ : OppositionStable d J)
    (hL : LatticeCut.finiteIndex (face d J) L) (hLδ : deltaFace d J ∈ L) :
    Free.BoundedPairing K (heightPart d J L) := by
  obtain ⟨hdom, _, _, _, hd⟩ := sections_regular d J L red hJ hL
  obtain ⟨_, hf, hs, _⟩ := sections_exhaustive d J L red hJ hLδ
  apply LatticeCut.bounded (heightGrading d J L) (height_connected d J L red) hf hs hd
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.ordinary red hr
  have h : p.parameters.RootSpaces := rank.ordinary_spaces red hr
  have := D_J_le_height_deltaFace d J h.support hr p.opposes hJ
  omega

/-- Full ungraded result for the concrete Cartan algebra. -/
theorem sections_properties (red : G.Reductive) (hJ : OppositionStable d J)
    (hL : LatticeCut.finiteIndex (face d J) L) (hLδ : deltaFace d J ∈ L) :
    RingProperties K (sections d J L) (D_J d J) := by
  obtain ⟨hdom, hft, _, hs, hd⟩ := sections_regular d J L red hJ hL
  refine LatticeCut.properties_of_height (gradedFiltration_comparison (heightGrading d J L))
    (heightGrading d J L) (height_connected d J L red) ?_ hs.strong hd
  intro m σ _ _ r h
  obtain ⟨hchain, N, _, hpair⟩ := height_bounded d J L red hJ hL hLδ m σ r h
  exact ⟨hchain, N, hpair⟩

/-- Both the filtered algebra and its positive height Rees algebra, with exact
dimensions. The input is a graded comparison with the lattice-restricted C. -/
theorem filtered_properties {R : Type} [CommRing R] [Algebra K R] {W : Increasing K R}
    (red : G.Reductive) (hJ : OppositionStable d J)
    (hL : LatticeCut.finiteIndex (face d J) L) (hLδ : deltaFace d J ∈ L)
    (E : Transfer.Height K W (heightPart d J L)) :
    RingProperties K R (D_J d J) ∧ RingProperties K W.rees (D_J d J + 1) := by
  obtain ⟨hdom, hft, _, _, hd⟩ := sections_regular d J L red hJ hL
  obtain ⟨_, hf, _, _⟩ := sections_exhaustive d J L red hJ hLδ
  let u (i : face d J) := 2 * d.height i.val
  let g₂ := LatticeCut.grading (cartanFaceFamily d J) L u (faceDoubleHeightGrading d J)
  have hc₂ := LatticeCut.connected (cartanFaceFamily d J) L u (faceDoubleHeight_connected d J red)
  refine LatticeCut.filtered_and_rees E (heightGrading d J L) (height_connected d J L red)
    g₂ hc₂ ?_ hf (height_bounded d J L red hJ hL hLδ) hd
  intro q x
  constructor
  · intro h i hi
    change d.height i.val ≠ q at hi
    exact h i (by change 2 * d.height i.val ≠ 2 * q; omega)
  · intro h i hi
    change 2 * d.height i.val ≠ 2 * q at hi
    exact h i (by change d.height i.val ≠ q; omega)

end FaceRegular
end
end CharTwo.AstraSprint

#print axioms CharTwo.AstraSprint.LatticeCut.filtered_and_rees
#print axioms CharTwo.AstraSprint.FaceRegular.sections_properties
#print axioms CharTwo.AstraSprint.FaceRegular.filtered_properties
