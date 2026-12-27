import PhaseTwo.ManuscriptEarlyKoszulTwist

/-! # Passage from linearity of twists to the next resolution term -/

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

variable (S : Series d R) (q : d.SectionData)

def AllTwists (n : ℕ) : Prop := ∀ μ, d.Dominant μ → Linear (S.twist q μ) n 0

variable {S q}

omit [CharP K 2] in
theorem AllTwists.colors (h : AllTwists S q n) (hμ : d.Dominant μ) (s : Finset I) :
    Linear (Koszul.colors (S.twist q μ) s) n 1 := by
  induction n using Nat.strong_induction_on generalizing μ s with
  | ind n ih =>
    have hm (i : I) : d.Dominant (μ + S.weight (atom i)) :=
      dominant_add hμ (S.dominant (atom_nonneg i))
    refine colors_linear _ (fun i => S.twist q (μ + S.weight (atom i)))
      (S.color_eq q μ) (fun i => h _ (hm i)) ?_ _
    intro j hj i s
    exact ih j hj (fun ν hν => (h _ hν).down hj.le) (hm i) s

omit [CharP K 2] in
theorem AllTwists.next (h : AllTwists S q n) : Next R n := by
  have hc := h.colors (dominant_zero d) Finset.univ
  rw [S.twist_zero,colors_all] at hc
  intro X Y f hf
  exact next_of_linear hc f hf

def Series.stride (S : Series d R) (hp : 0 < p) : Series d (R.stride hp) where
  weight := S.weight.comp (nsmulAddMonoidHom (α := D I) p)
  dominant ha := S.dominant ((stride_nonneg hp).mpr ha)
  piece ha := S.piece ((stride_nonneg hp).mpr ha)

variable (S q)

omit [Fintype I] [CharP K 2] [Algebra.FiniteType K A] in
theorem Series.stride_weight (hp : 0 < p) (a : D I) :
    (S.stride hp).weight a = p • S.weight a := map_nsmul S.weight p a

omit [CharP K 2] in
theorem Series.stride_twist (hp : 0 < p) (μ : F.P) :
    (S.twist q μ).stride hp = (S.stride hp).twist q μ := by
  apply Parts.ext
  intro a
  change S.twist q μ (p • a) = _
  by_cases h : 0 ≤ a
  · rw [S.twist_eq q _ ((stride_nonneg hp).mpr h),(S.stride hp).twist_eq q _ h]
    rfl
  · rw [S.twist_neg q _ (mt (stride_nonneg hp).mp h),(S.stride hp).twist_neg q _ h]

end
end PhaseTwo.Manuscript.Koszul
