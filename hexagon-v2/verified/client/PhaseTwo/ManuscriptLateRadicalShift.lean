import PhaseTwo.ManuscriptLateRadical
import PhaseTwo.SpanSparse

/-! # Theorem 12.6, stability of the omitted summands

A root parameter moves a weight vector through its root string.
A string starting in one component cannot have a nonzero term from
another. Its only possible toral term is the rank-one bracket.
-/
namespace PhaseTwo.ManuscriptLate.Metric.Frame
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.Rigidity
open PhaseTwo.ManuscriptLate.SymplecticBlocks
set_option autoImplicit false
set_option maxHeartbeats 840000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b : F.P} {x : G.lie} (M : Frame d)

def Contains (W : Submodule K G.lie) : Prop :=
  (∀ ⦃b x⦄, b ≠ 0 → Quiet d b → F.T.Weight b x → x ∈ W) ∧
  ∀ i : Node d, InC i → (rootAt M.p i).corootTangent ∈ W

variable {W : Submodule K G.lie}

include M in
theorem root_term (hW : M.Contains W) (ha : a ∈ d.signedRoots)
    (q : F.Parameter a) (hq : q.vector ≠ 0)
    (hm : ∀ x, Quiet d a → F.T.Weight (-a) x → G.model.ad x q.vector ∈ W)
    (hb : b ≠ 0) (hu : Quiet d b) (hx : F.T.Weight b x) (hx0 : x ≠ 0) (n : ℕ) :
    q.term x n ∈ W := by
  by_cases hn : n = 0
  · rw [hn,q.term_zero]
    exact hW.1 hb hu hx
  by_cases hv : q.term x n = 0
  · rw [hv]
    exact W.zero_mem
  have hw := q.term_weight hx n
  have h : Quiet d a := by
    by_contra h'
    have hv' := (M.side q.vector_weight hq).resolve_left h'
    rcases M.side hw hv with hs|hs
    · apply h'
      intro i hi
      have he := hs i hi
      rw [add_pair,hu i hi,smul_pair,zero_add] at he
      exact (mul_eq_zero.mp he).resolve_left (by omega)
    have he : Active d b := by
      have h₀ := hs.add ((hv'.smul (n : ℤ)).neg)
      simpa only [add_neg_cancel_right] using h₀
    exact hb (M.disjoint he hu)
  by_cases he : b + (n : ℤ) • a = 0
  · by_cases hn1 : n = 1
    · rw [hn1,Nat.cast_one,one_smul] at he
      rw [hn1,q.term_one]
      exact hm x h (by rwa [← eq_neg_of_add_eq_zero_left he])
    have hmul : b = (n : ℤ) • (-a) := by
      rw [smul_neg]
      exact eq_neg_of_add_eq_zero_left he
    exact (hx0 (signed_multiple_zero M.rank.support M.nd (signed_neg ha) n
      (by omega) (by rwa [← hmul]))).elim
  exact hW.1 he (hu.add (h.smul _)) hw

theorem shift (hW : M.Contains W) (ha : a ∈ d.signedRoots)
    (q : F.Parameter a) (hq : q.vector ≠ 0)
    (hm : ∀ x, Quiet d a → F.T.Weight (-a) x → G.model.ad x q.vector ∈ W)
    (u : K) : M.Contains (W.comap (localAd (q.u u))) := by
  constructor
  · intro b x hb hu hx
    change localAd (q.u u) x ∈ W
    by_cases hx0 : x = 0
    · rw [hx0,map_zero]
      exact W.zero_mem
    obtain ⟨N,_,he⟩ := q.expansion x
    rw [he]
    exact Submodule.sum_mem W fun n _ => W.smul_mem _ (M.root_term hW ha q hq hm hb hu hx hx0 n)
  intro i hi
  change localAd (q.u u) _ ∈ W
  rw [PhaseTwo.Span.torus_shift M.rank.support M.nd ha q u (rootAt M.p i).coroot_mem]
  apply W.add_mem (hW.2 i hi)
  apply W.smul_mem
  by_cases h : Quiet d a
  · have hn : a ≠ 0 := by
      rcases (d.mem_signedRoots _).mp ha with h|h
      · exact ((d.positive _).mp h).1
      exact fun e => ((d.positive _).mp h).1 (by rw [e,neg_zero])
    exact W.smul_mem _ (hW.1 hn h q.vector_weight)
  have hv := (M.side q.vector_weight hq).resolve_left h
  rw [Root.coroot_pair,hv _ hi,Int.cast_zero,zero_smul]
  exact W.zero_mem

end
end PhaseTwo.ManuscriptLate.Metric.Frame
