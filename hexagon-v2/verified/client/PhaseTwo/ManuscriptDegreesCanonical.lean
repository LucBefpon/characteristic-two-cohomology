import PhaseTwo.ManuscriptDegreesSocleDegree
import AstraSprint.OrbitPoincare

/-! # The shift over the original scalar structure of the invariant algebra -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Generic
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Normalize
open CharTwo.Extension2C.PoincareAlgebra MvPolynomial

open CharTwo.AffineGroup.AlgebraAction CharTwo.Lattice
open CharTwo.Vertex.Transfer CharTwo.AstraSprint.Orbit
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Extension2C.PoincareOrbits
variable {K A S : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)
  {Y : G.AlgebraAction S} {y : S →ₐ[K] K} {H : ℤ → S → Prop} 

theorem canonical_original (red : G.Reductive) (hJ : OppositionStable d J)
    {R : Type} [CommRing R] [Algebra K R] [IsDomain R] {HR : ℤ → R → Prop}
    (L : Grading (algebraMap K R) HR)
    (T : Transfer.Split K (faceDegreePart d J) (fun q (x : Untwist K R) => HR q x.val)) :
    ∃ ω : Canonical.Omega L.indexed (D_J d J) (d.degree (deltaFace d J)),
      Canonical.Generates ω := by
  let := red.domain
  obtain ⟨rank, hr_nd⟩ := root_structure K G red F d
  let p_ord := rank.ordinary red hr_nd
  have hsp : p_ord.parameters.RootSpaces := rank.ordinary_spaces red hr_nd
  have hδ : deltaFace d J ∈ face d J := (deltaFace_mem_face hsp.support hr_nd p_ord.opposes hJ).1
  have hdeg_nonneg : 0 ≤ d.degree (deltaFace d J) :=
    d.degree_nonneg (faceToΛ d J ⟨deltaFace d J, hδ⟩)
  obtain ⟨k, m, N₀, hk, hm, σ₀, B₀, hσ₀, hB₀, w₀, ru, gu, Pu, hcard, ⟨τ₀, hτ₀⟩, hdeg⟩ :=
    filtered_face_rescaled_presentation d J red hJ L.untwist T
  let r₀ := Untwist.val ∘ ru
  let g₀ := Untwist.val ∘ gu
  have PR : Presentation K (rescalePart HR k) (k * m) (fun j => k * w₀ j) r₀ g₀ :=
    Free.Presentation.original Pu
  let Lk := rescaleGrading L k hk
  have hk0 : (k : ℤ) ≠ 0 := by omega
  have hFB₀ : FreeBasis K HR m w₀ r₀ g₀ := by
    refine ⟨hm, ?_, ?_, PR.independent, PR.spanning⟩
    · intro i
      have hp := PR.parameter i
      unfold rescalePart at hp
      rw [Nat.cast_mul, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hk0] at hp
      exact hp
    · intro b
      have hg := PR.generator b
      unfold rescalePart at hg
      rw [Nat.cast_mul, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hk0] at hg
      exact hg
  obtain ⟨b₀, hb₀⟩ := hFB₀.zero_shift L
  have hwb : k * w₀ (τ₀ b₀) = k * N₀ := by
    have h1 := hτ₀ b₀
    rw [hb₀, zero_add] at h1
    rw [h1]
  have hsym : ∀ j : B₀, k * w₀ j + k * w₀ (τ₀ j) = k * w₀ (τ₀ b₀) := fun j => by
    rw [← mul_add, hτ₀ j, hwb]
  have hp : ((k * w₀ (τ₀ b₀) : ℕ) : ℤ) + (k : ℤ) * d.degree (deltaFace d J) =
      ((k * m : ℕ) : ℤ) * Fintype.card σ₀ := by
    rw [hwb, hcard]
    have h1 : ((m * D_J d J : ℕ) : ℤ) = ((d.degree (deltaFace d J)).toNat + N₀ : ℕ) :=
      congrArg (Nat.cast : ℕ → ℤ) hdeg
    push_cast at h1 ⊢
    rw [Int.toNat_of_nonneg hdeg_nonneg] at h1
    nlinarith
  have hcan_k := Vertex.Duality.canonical (U := Lk.indexed) PR Lk hsym hp
  rw [hcard, rescaleGrading_indexed_eq] at hcan_k
  exact exists_canonical_of_rescaled L.indexed hk hcan_k

end Generic

end
end PhaseTwo.ManuscriptDegrees
