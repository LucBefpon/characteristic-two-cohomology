import PhaseTwo.ManuscriptEarlyKoszulCycleModule
import PhaseTwo.ManuscriptEarlyKoszulHighProduct

/-! # The threshold for an individual generator -/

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

def TrivialInDegree (S : Series d R) (q : d.SectionData) (μ : F.P)
    (f : Arrow R X Y) (n t : ℕ) (v : Ambient A X) :=
  ∀ a, (n:ℤ) < size a → ∀ w : (S.family q μ).sums,
    value (a,t) (w • v) ∈ trivialCycles f (S.twist q (ray d μ t)) a

theorem high_tag (red : G.Reductive) (hμ : d.Dominant μ) (hf : Stage R n f)
    {z} (hz : z ∈ pureCycles S q μ f) :
    ∃ N : ℕ, ∀ t ≥ N, TrivialInDegree S q μ f n t z := by
  obtain ⟨b,r,x,hx,rfl⟩ := hz
  obtain ⟨m,hm⟩ : ∃ m : ℕ, (n:ℤ) < size b →
      d.inducedSpace (m • direction d μ) ≤ ann S q f b (m • direction d μ) := by
    by_cases h : (n:ℤ) < size b
    · obtain ⟨m,hm⟩ := ann_large red S q hf h hμ
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  refine ⟨m+r,?_⟩
  intro t ht a ha w
  induction w using (S.family q μ).induction with
  | zero => rw [zero_smul,value_zero];exact Submodule.zero_mem _
  | add w v hw hv => rw [add_smul,value_add];exact Submodule.add_mem _ hw hv
  | hom p u =>
    obtain ⟨c,l⟩ := p
    rw [tag_mul]
    by_cases h : (a,t) = (c,l)+(b,r)
    · obtain ⟨rfl,rfl⟩ : a = c+b ∧ t = l+r := Prod.mk.inj h
      rw [← h,value_tag]
      exact high_product red hμ hx u.property hm (by omega) ha
    · rw [value_other h];exact Submodule.zero_mem _

omit [CharP K 2] in
theorem trivial_in_degree_span {t : ℕ} {s : Set (Ambient A X)}
    (hs : ∀ z ∈ s, TrivialInDegree S q μ f n t z) {v}
    (hv : v ∈ Submodule.span (S.family q μ).sums s) : TrivialInDegree S q μ f n t v := by
  intro a ha w
  induction hv using Submodule.span_induction generalizing w with
  | mem x hx => exact hs x hx a ha w
  | zero => rw [smul_zero,value_zero];exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [smul_add,value_add];exact Submodule.add_mem _ (hx w) (hy w)
  | smul c _ _ hx => rw [smul_smul];exact hx _

end
end PhaseTwo.Manuscript.Koszul
