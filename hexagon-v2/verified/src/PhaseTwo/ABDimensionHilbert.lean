import PhaseTwo.ABDimensionCharacters

/-! # Hilbert series over arbitrary, including imperfect, fields -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {E : Type} [Field E] [Algebra K E]
variable [IsAlgClosed E] {F : (G.extendField E).Flag} (red : G.Reductive) (d : F.Data)


/-- Dimension generating function of the original Yoneda algebra. -/
def hilbert (G : AffineGroup K A) : Formal.Series ℕ :=
  Formal.sum (fun q => Module.finrank K (G.FirstExtq q)) id Formal.locallyFinite_id

theorem coefficient (G : AffineGroup K A) (q : ℕ) :
    MvPowerSeries.coeff (Finsupp.single () q) (hilbert G) = Module.finrank K (G.FirstExtq q) :=
  Formal.coefficient_id _ q

theorem hilbert_scalar (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] [CharP L 2] :
    hilbert G = hilbert (G.extendField L) := by
  apply Formal.ext
  intro q
  rw [coefficient,coefficient,finrank_degree G L]

include red in
theorem geometric_finite : Formal.LocallyFinite d.charDegree := by
  let := charP_of_injective_algebraMap (algebraMap K E).injective 2
  exact d.charDegree_finite (red.extendField E)

include red in
theorem geometric_exponent (i : d.Λ) :
    (d.charDegree i : ℤ) = Lattice.pair i.val (∑ b ∈ d.cascade, d.coroot b) := by
  let := charP_of_injective_algebraMap (algebraMap K E).injective 2
  exact (Direct.at_flag d (red.extendField E)).exponent i

/-- Only the section modules and the indexing lattice use the geometric field. -/
def sections : Formal.Series ℕ :=
  Formal.sum (fun i : d.Λ => Module.finrank E (d.nabla i.val)) d.charDegree
    (geometric_finite red d)

/-- The imperfect-field form of the Hilbert series identity in Theorem B. -/
theorem hilbert_series : hilbert G = sections red d := by
  let := charP_of_injective_algebraMap (algebraMap K E).injective 2
  exact (hilbert_scalar G E).trans (series_closed d (red.extendField E))

include red in
/-- The same formula degree by degree, using the integral pairing without truncation. -/
theorem hilbert_coefficient (q : ℕ) (S : Finset d.Λ)
    (hs : ∀ i, i ∈ S ↔ Lattice.pair i.val (∑ b ∈ d.cascade, d.coroot b) = q) :
    Module.finrank K (G.FirstExtq q) = ∑ i ∈ S, Module.finrank E (d.nabla i.val) := by
  have hc (i : d.Λ) : i ∈ S ↔ d.charDegree i = q := by
    rw [hs,← geometric_exponent red d i,Nat.cast_inj]
  rw [← coefficient,hilbert_series red d,sections,Formal.coefficient _ _ _ q S hc]

end
end PhaseTwo.ABDimension
