import PhaseTwo.ManuscriptEarlyKoszulDirection

/-! # The section ring with one extra twisting direction -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ}

variable {X Y Z : Slots I} {f : Arrow R X Y} {S : Series d R} {q : d.SectionData}
  {x y : X.idx → A} {u v : A}

variable (S : Series d R) (q : d.SectionData) (μ : F.P)

abbrev Label (I : Type) := D I × ℕ

def Series.total (z : Label I) := z.2 • direction d μ + S.weight z.1

omit [Fintype I] [CharP K 2] [Algebra.FiniteType K A] in
theorem Series.total_add (z w : Label I) :
    S.total μ (z+w) = S.total μ z + S.total μ w := by
  simp only [total,Prod.snd_add,Prod.fst_add,map_add,add_smul]
  abel

omit [Fintype I] in
theorem Series.total_dom (red : G.Reductive) (hμ : d.Dominant μ)
    {z : Label I} (hz : 0 ≤ z.1) : d.Dominant (S.total μ z) :=
  dominant_add (dom_mul (direction_dom red hμ) z.2) (S.dominant hz)

def Series.family : IndexedAlgebra K A (Label I) where
  space z := S.twist q (z.2 • direction d μ) z.1
  one := by
    change (1:A) ∈ S.twist q ((0:ℕ) • direction d μ) 0
    rw [zero_smul,S.twist_zero q]
    exact R.unit
  mul {z w x y} hx hy := by
    by_cases h : x = 0
    · rw [h,zero_mul];exact Submodule.zero_mem _
    by_cases h' : y = 0
    · rw [h',mul_zero];exact Submodule.zero_mem _
    have hz := (S.twist q _).pos hx h
    have hw := (S.twist q _).pos hy h'
    have hl : 0 ≤ (z+w).1 := add_nonneg hz hw
    rw [S.twist_eq q _ hl]
    change _ ∈ d.inducedSpace (S.total μ (z+w))
    rw [S.total_add]
    exact inducedSpace_mul (S.twist_mem q hx) (S.twist_mem q hy)

variable {S q μ}

omit [CharP K 2] in
theorem family_eq {z : Label I} (hz : 0 ≤ z.1) :
    (S.family q μ).space z = d.inducedSpace (S.total μ z) :=
  S.twist_eq q _ hz

omit [CharP K 2] in
theorem family_pos {z : Label I} (hx : u ∈ (S.family q μ).space z) (hu : u ≠ 0) :
    0 ≤ z.1 := (S.twist q _).pos hx hu

omit [CharP K 2] in
theorem Series.family_finite (S : Series d R) (q : d.SectionData) (μ : F.P) (z : Label I) :
    Module.Finite K ((S.family q μ).space z) := (S.twist q _).finite _

theorem family_mul (red : G.Reductive) (hμ : d.Dominant μ)
    {z w : Label I} (hz : 0 ≤ z.1) (hw : 0 ≤ w.1) :
    (S.family q μ).space (z+w) = (S.family q μ).space z * (S.family q μ).space w := by
  have hl : 0 ≤ (z+w).1 := add_nonneg hz hw
  rw [family_eq hl,family_eq hz,family_eq hw,S.total_add,
    multiplication red d (S.total_dom μ red hμ hz) (S.total_dom μ red hμ hw)]

end
end PhaseTwo.Manuscript.Koszul
