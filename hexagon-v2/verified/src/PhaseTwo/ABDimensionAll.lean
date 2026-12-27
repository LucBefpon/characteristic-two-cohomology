import PhaseTwo.ABDimensionHilbert
import PhaseTwo.ABDimensionOrder
import PhaseTwo.ABDimensionForms

/-! # The dimension part of Theorem B and the numerical character identity over the original field -/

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


open ABReview

/-- The four finite-dimensional spaces refer to the original field. -/
structure DegreeFacts (red : G.Reductive) (q : ℕ) : Prop where
  ext : Module.Finite K (G.FirstExtq q)
  bar : Module.Finite K (G.Hq q)
  tate : Module.Finite K (tatePiece red q)
  order : Module.Finite K (orderPiece G q)
  bar_rank : Module.finrank K (G.Hq q) = Module.finrank K (G.FirstExtq q)
  tate_rank : Module.finrank K (tatePiece red q) = Module.finrank K (G.FirstExtq q)
  order_rank : Module.finrank K (orderPiece G q) = Module.finrank K (G.FirstExtq q)
  scalar_rank : ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2],
    Module.finrank K (G.FirstExtq q) = Module.finrank L ((G.extendField L).FirstExtq q)
  geometric_rank : ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L],
    Module.finrank K (G.FirstExtq q) =
      Module.finrank L (Untwist.sub ((G.extendField L).FirstExtq q))

theorem degree_facts (q : ℕ) : DegreeFacts red q where
  ext := finite_degree red q
  bar := bar_finite red q
  tate := tate_finite red q
  order := order_finite red q
  bar_rank := (barEquiv G q).finrank_eq
  tate_rank := (tateEquiv red q).finrank_eq.symm
  order_rank := (orderEquiv red q).finrank_eq
  scalar_rank L := finrank_degree G L q
  geometric_rank L := finrank_geometric red L q

structure DimensionFacts (red : G.Reductive) (d : F.Data) : Prop where
  ext : ringKrullDim G.FirstExt = (d.N + d.r : ℕ)
  bar : ringKrullDim G.H = (d.N + d.r : ℕ)
  tate : ringKrullDim G.T = (d.N + d.r : ℕ)
  finite : Formal.LocallyFinite d.charDegree
  finite_sections : ∀ i : d.Λ, Module.Finite E (d.nabla i.val)
  exponent : ∀ i : d.Λ,
    (d.charDegree i : ℤ) = Lattice.pair i.val (∑ b ∈ d.cascade, d.coroot b)
  degree : ∀ q : ℕ, DegreeFacts red q
  series : hilbert G = sections red d
  bar_series : Formal.sum (fun q => Module.finrank K (G.Hq q)) id Formal.locallyFinite_id =
    sections red d
  tate_series : Formal.sum (fun q => Module.finrank K (tatePiece red q)) id
    Formal.locallyFinite_id = sections red d
  order_series : Formal.sum (fun q => Module.finrank K (orderPiece G q)) id
    Formal.locallyFinite_id = sections red d

theorem theoremB (red : G.Reductive) (d : F.Data) : DimensionFacts red d where
  ext := ext_dimension red d
  bar := bar_dimension red d
  tate := tate_dimension red d
  finite := geometric_finite red d
  finite_sections := by
    let := charP_of_injective_algebraMap (algebraMap K E).injective 2
    exact (Direct.at_flag d (red.extendField E)).finite_sections
  exponent := geometric_exponent red d
  degree := degree_facts red
  series := hilbert_series red d
  bar_series := by
    rw [funext (fun q => (degree_facts red q).bar_rank)]
    exact hilbert_series red d
  tate_series := by
    rw [funext (fun q => (degree_facts red q).tate_rank)]
    exact hilbert_series red d
  order_series := by
    rw [funext (fun q => (degree_facts red q).order_rank)]
    exact hilbert_series red d

end
end PhaseTwo.ABDimension
