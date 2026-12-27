import PhaseTwo.ManuscriptSpringerApprox

/-!
# Polynomial coordinates on each attracting subgroup
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

variable [Infinite K] [Fintype ι]
namespace Frame
variable {e : Frame F η ι} {s u : Finset ι} {w v : Patch G ι}

theorem eventually (e : Frame F η ι) : ∃ n : ℕ, 0 < n ∧ ∀ i, e.degree i < n := by
  refine ⟨(∑ i, e.degree i) + 1, Nat.succ_pos _,fun i => ?_⟩
  exact Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem enough (e : Frame F η ι) (hn : 0 < n) (hb : ∀ i, e.degree i < n)
    {x : G.Point K} (h : OrderAt η n x) : x = 1 := by
  apply OrderAt.identity (η := η)
  intro m
  rcases le_total m n with hm|hm
  · exact h.shorten hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    obtain ⟨v,hv,he⟩ := ih.leading (hn.trans_le hm)
    have hz := e.spans m (hn.trans_le hm) v he
    have hc : e.layer m = ∅ := by
      ext i
      simp only [layer,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      exact ((hb i).trans_le hm).ne
    change ∑ i ∈ e.layer m, _ = v at hz
    rw [hc,Finset.sum_empty] at hz
    rw [←hz] at hv
    exact hv.step (hn.trans_le hm)

structure Chart (e : Frame F η ι) where
  patch : Patch G ι
  coord : ι → A
  word : e.Word Finset.univ patch
  covers : ∀ x ∈ F.T.rising η, atPoint patch (fun i => x.eval (coord i)) = x

theorem chart (e : Frame F η ι) : Nonempty e.Chart := by
  obtain ⟨n,hn,hb⟩ := e.eventually
  have h : e.Approx n := by
    clear hb
    change 1 ≤ n at hn
    induction n, hn using Nat.le_induction with
    | base => exact e.first
    | succ k hk ih => exact ih.step hk
  obtain ⟨w,a,hw,ha⟩ := h
  have he : e.cut n = Finset.univ := Finset.filter_true_of_mem (fun i _ => hb i)
  rw [he] at hw
  exact ⟨⟨w,a,hw,fun x hx => inv_mul_eq_one.mp (e.enough hn hb (ha x hx))⟩⟩

end Frame

end
end PhaseTwo.ManuscriptSpringer
