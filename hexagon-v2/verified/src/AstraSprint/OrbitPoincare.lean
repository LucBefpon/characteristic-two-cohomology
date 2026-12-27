import AstraSprint.OrbitHighest
import CharTwo.BarStabilizer

/-!
# Poincaré series of the invariant algebra of the actual affine locus

The hypotheses are geometric and one highest-line test. In particular
there is no assumed field-degree equality, no assumed comparison of graded
algebras, and no assumption about filtrations of kernels.
-/

noncomputable section

namespace CharTwo.AstraSprint.Orbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Transfer
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.FaceAndDoubleRees
open CharTwo.Extension2C.PoincareAlgebra CharTwo.Extension2C.PoincareOrbits
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {K A S : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Finset F.P}
  {Y : G.AlgebraAction S} {y : S →ₐ[K] K} {π : G.Cone →ₐ[K] S}

/-- The defect is defined with the actual differential of the orbit map. -/
def defect (m : ℕ) (Y : G.AlgebraAction S) (y : S →ₐ[K] K) : ℕ :=
  m - Module.finrank K (LinearMap.range (Y.orbitDifferential y))

/-- The precise Section 11 numerator, with its square parameters, perfect
pairing, free graded basis, evaluation at one and canonical shift.
Here `GS` grades the locus, and `L` grades its invariant algebra. -/
def Numerator (d : F.Data) (J : Finset F.P) (red : G.Reductive)
    (Y : G.AlgebraAction S) (y : S →ₐ[K] K)
    {HS : ℤ → S → Prop} (GS : Grading (algebraMap K S) HS)
    (L : Grading (algebraMap K Y.firstInvariants) (fun q x => HS q x.val)) : Prop :=
  let R := ↥Y.firstInvariants
  let HR := (fun q (x : R) => HS q x.val)
  let m := D_J d J
  let a := (d.degree (deltaFace d J)).toNat
  hilbSeries L = faceSumSeries d J red ∧
  (∃ (σ : Type) (_ : Fintype σ) (ℓ : σ → S) (x : σ → R),
    Fintype.card σ = m ∧
    Normalize.Normalized (GS.part 1) ℓ ∧
    (∀ i, (x i).val = (ℓ i) ^ 2) ∧
    System K HR 2 x ∧
    Regular.Chain x ∅ ∧
    a ≤ 2 * m ∧
    PairingAt K x HR (2 * m - a) ∧
    (∃ φ : (R ⧸ generated x Finset.univ) →ₗ[K] K,
      (∀ (q : ℤ) (z : R ⧸ generated x Finset.univ),
        q ≠ ((2 * m - a : ℕ) : ℤ) → z ∈ FreeBasis.quotPart L x q → φ z = 0) ∧
      (∀ (q : ℕ) (z : R ⧸ generated x Finset.univ),
        z ∈ FreeBasis.quotPart L x q → z ≠ 0 →
        q ≤ 2 * m - a ∧ ∃ z' ∈ FreeBasis.quotPart L x (2 * m - a - q : ℕ), φ (z * z') ≠ 0)) ∧
    ∃ (B : Type) (_ : Fintype B) (w : B → ℕ) (g : B → R),
      FreeBasis K HR 2 w x g ∧
      (1 - seriesT ^ 2) ^ m * hilbSeries L = ofPoly (numPolyZ w) ∧
      (∀ j, (numPoly w).coeff j = Module.finrank K (FreeBasis.quotPart L x (j : ℤ))) ∧
      (numPoly w).natDegree = 2 * m - a ∧
      (numPoly w).coeff 0 = 1 ∧
      (numPoly w).coeff (2 * m - a) = 1 ∧
      (numPoly w).reverse = numPoly w ∧
      (∀ j ≤ 2 * m - a, (numPoly w).coeff (2 * m - a - j) = (numPoly w).coeff j) ∧
      (∃ degZ : ℕ, HasConeDegree GS m degZ ∧
        (numPoly w).eval 1 = 2 ^ defect m Y y * degZ)) ∧
  ((∃ e : Canonical.Omega L.untwist.indexed m (d.degree (deltaFace d J)),
      Canonical.Generates e) ∧
    (∀ p : ℕ, p ≠ m → ∀ q : ℤ,
      Subsingleton (Canonical.LocalCohomology L.untwist.indexed p q)) ∧
    ((∀ (p : ℕ) (q : ℤ), Nontrivial (Canonical.LocalCohomology L.untwist.indexed p q) →
      p = m ∧ q ≤ -d.degree (deltaFace d J) ∧
      (p : ℤ) + q ≤ (m : ℤ) - d.degree (deltaFace d J)) ∧
      Nontrivial (Canonical.LocalCohomology L.untwist.indexed m (-d.degree (deltaFace d J)))))

/-- The coordinate-square field degree follows from the orbit row and
the bound on the differential of a dense orbit. -/
theorem lower_degree_defect [IsDomain S] [Algebra.FiniteType K S]
    (red : G.Reductive) {m : ℕ}
    (h : Y.OrbitRow y (AlgHom.id K Y.firstInvariants) F m) :
    Degree.degree (h.lower red.smooth) (h.lower_injective red.smooth) =
      2 ^ defect m Y y := by
  have hb := orbit_rank_bound (X := Y) (y := y)
    (fun b hb => h.detects b (fun g _ => hb g)) h.dimension
  exact h.lower_degree red.smooth (Nat.add_sub_of_le hb)

/-- Insert the orbit-row degree into the same graded free basis that
computes the Hilbert numerator. -/
theorem numerator_of_row [Algebra.FiniteType K S]
    (red : G.Reductive) (hJ : OppositionStable d J)
    {HS : ℤ → S → Prop} (GS : Grading (algebraMap K S) HS) (hStd : StandardGraded K GS)
    (L : Grading (algebraMap K Y.firstInvariants) (fun q x => HS q x.val))
    (T : Transfer.Split K (faceDegreePart d J)
      (fun q (x : Untwist K Y.firstInvariants) => HS q x.val.val))
    (row : Y.OrbitRow y (AlgHom.id K Y.firstInvariants) F (D_J d J)) :
    Numerator d J red Y y GS L := by
  let _ := row.domain
  have hsq : ∀ s : S, ∃ a : Y.firstInvariants, Y.firstInvariants.val a = s ^ 2 :=
    row.contains_squares
  have hinj : Function.Injective Y.firstInvariants.val := Subtype.val_injective
  obtain ⟨hs, ⟨σ, hσ, ℓ, x, hcard, hℓ, hx, hsys, hch, hle, hpair, hperf,
    B, hB, w, g, hfree, hser, hc, hn, h₀, ht, hp, hsym, heval⟩, hcan⟩ :=
    poincare_orbit_closure d J red hJ GS hStd L Y.firstInvariants.val hinj
      (fun _ _ => Iff.rfl) hsq T
  obtain ⟨degZ, hdegZ, heq⟩ := heval
  have hf := finrank_sqSubring_eq_degree Y.firstInvariants.val hinj hsq
    (row.lower red.smooth) (row.middle_lower red.smooth) (row.lower_injective red.smooth)
  rw [hf, lower_degree_defect red row] at heq
  exact ⟨hs, ⟨σ, hσ, ℓ, x, hcard, hℓ, hx, hsys, hch, hle, hpair, hperf,
    B, hB, w, g, hfree, hser, hc, hn, h₀, ht, hp, hsym, ⟨degZ, hdegZ, heq⟩⟩, hcan⟩

/-- A conical equivariant quotient with a representative as in Section 8
and one nonzero ambient highest line. All orbit-algebra and degree
comparisons are conclusions. The orbit row uses the actual identity
inclusion into first-kernel invariants. -/
theorem poincare_of_open (red : G.Reductive) (hJ : OppositionStable d J)
    (he : (G.coneAction red.smooth).Equivariant Y π)
    (hπ : Function.Surjective π)
    (hcone : IsHomogeneousConeIdeal G (RingHom.ker π.toRingHom))
    (hB : Y.BorelOrbit y F)
    (hT : ∀ t ∈ torusFaceKernel d J, F.T.τ t ∈ Y.stabilizer y)
    (hδ : DeltaSurvives d J (G.cupUntwist red.smooth) (restrictU he)) :
    (∀ u : d.UpperIso (G.cupUntwist red.smooth),
      ∀ i : d.Λ, i ∈ survivingWeights u (restrictU he) ↔ i.val ∈ face d J) ∧
    Function.Surjective (restrictU he) ∧
    Y.OrbitRow y (AlgHom.id K Y.firstInvariants) F (D_J d J) ∧
    ∃ L : Grading (algebraMap K Y.firstInvariants) (firstPart Y π),
      Numerator d J red Y y (locusGrading π hπ hcone) L := by
  let _ := red.domain
  let _ := Function.Injective.isDomain (Y.orbitAt y) hB.detects.injective
  let _ : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let _ : Algebra.FiniteType K S := Algebra.FiniteType.of_surjective _ hπ
  let _ : IsDomain (Untwist K Y.firstInvariants) := inferInstanceAs (IsDomain Y.firstInvariants)
  obtain ⟨u⟩ := (theoremB K G red F d).cohomology_weights.upper
  obtain ⟨v⟩ := (theoremB K G red F d).cohomology_weights.height
  have heq := restrictU_equivariant he
  obtain ⟨hhab, hf⟩ := open_lift_and_face red hJ u heq hB hT hδ
  obtain ⟨hs, ⟨T⟩⟩ := face_split red he hπ hcone u hhab hJ hf
  let H := restriction_face_transfer red u v heq hhab hJ hf
  have hsq (s : S) : ∃ a : Y.firstInvariants, a.val = s ^ 2 :=
    ⟨⟨_, Y.squares_le (sq_mem K s)⟩, rfl⟩
  have row : Y.OrbitRow y (AlgHom.id K Y.firstInvariants) F (D_J d J) :=
    (face_orbit_saturation (f := AlgHom.id K Y.firstInvariants) red hJ
      (firstAction Y red.smooth) (first_factors Y red.smooth) (first_equivariant Y red.smooth)
      H hB hT Function.injective_id hsq).2.2
  let L := firstGrading red he hπ hcone hs
  exact ⟨fun u' => (open_lift_and_face red hJ u' heq hB hT hδ).2,
    hs, row, L, numerator_of_row red hJ (locusGrading π hπ hcone)
      (locus_standard π hπ hcone) L T row⟩

end CharTwo.AstraSprint.Orbit
