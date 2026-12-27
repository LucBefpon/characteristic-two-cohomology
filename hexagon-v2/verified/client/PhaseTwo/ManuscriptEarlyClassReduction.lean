import PhaseTwo.ManuscriptEarlyClassWeyl

/-! # Removing leading orbit sums by descending height -/

namespace PhaseTwo.Manuscript.ClassFunctions
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def Triangular (d : F.Data) : Prop :=
  ∀ a, d.Dominant a → ∃ (p : F.P →₀ K) (f : A), Represents F p f ∧
    p a = 1 ∧ ∀ b, d.height a ≤ d.height b → b ≠ a → p b = 0

variable {p q : F.P →₀ K} {f h : A}

theorem Represents.restore (hq : Represents F q h) (k : K)
    (hf : Represents F (p - k • q) f) :
    Represents F p (f + k • h) := by
  constructor
  · intro g x
    rw [map_add,map_add,map_smul,map_smul,hf.1,hq.1]
  intro t
  rw [map_add,map_smul,hf.2,hq.2,map_sub,map_smul,sub_add_cancel]

theorem Invariant.remove (hp : Invariant d p) (hq : Invariant d q) (k : K) :
    Invariant d (p - k • q) := by
  intro a ha b
  rw [Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.sub_apply,Finsupp.smul_apply,
    hp a ha b,hq a ha b]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
include red

theorem below_zero (hp : Invariant d p) (hle : ∀ a ∈ p.support, d.height a < 0) :
    p = 0 := by
  by_contra hn
  obtain ⟨b,hb,ht⟩ := p.support.exists_max_image d.height (Finsupp.support_nonempty_iff.mpr hn)
  have h := dominant_max red hp hb ht
  have h0 : 0 ≤ d.height b := by rw [d.height_sum]; exact Finset.sum_nonneg h
  exact (hle b hb).not_ge h0

theorem reduce_height (ht : Triangular d) (p : F.P →₀ K) (hp : Invariant d p) (n : ℕ)
    (hle : ∀ a ∈ p.support, d.height a < n) : ∃ f, Represents F p f := by
  classical
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero] at hle
    rw [below_zero red hp hle]
    exact ⟨0,fun _ _ => by rw [map_zero,map_zero], fun _ => by rw [map_zero,map_zero]⟩
  | succ n ih =>
    have step (S : Finset F.P) (q : F.P →₀ K) (hq : Invariant d q)
        (hs : ∀ b ∈ q.support, d.height b < n ∨ b ∈ S ∧ d.height b = n) :
        ∃ f, Represents F q f := by
      induction S using Finset.induction_on generalizing q with
      | empty =>
        exact ih q hq (fun b hb => (hs b hb).resolve_right fun h => Finset.notMem_empty _ h.1)
      | @insert a S ha ihS =>
        by_cases htop : a ∈ q.support ∧ d.height a = n
        · have hd := dominant_max red hq htop.1 (fun b hb => by
            have := hs b hb
            omega)
          obtain ⟨u,h,hrep,hu,hbound⟩ := ht a hd
          have h' := hq.remove (hrep.invariant d) (q a)
          obtain ⟨f,hf⟩ := ihS _ h' (by
            intro b hb
            rw [Finsupp.mem_support_iff,Finsupp.sub_apply,Finsupp.smul_apply] at hb
            have hba : b ≠ a := by
              rintro rfl
              rw [hu,smul_eq_mul,mul_one,sub_self] at hb
              exact hb rfl
            by_cases hlt : d.height b < n
            · exact Or.inl hlt
            rw [hbound b (by omega) hba,smul_zero,sub_zero] at hb
            obtain ⟨hmem,he⟩ := (hs b (Finsupp.mem_support_iff.mpr hb)).resolve_left hlt
            exact Or.inr ⟨(Finset.mem_insert.mp hmem).resolve_left hba,he⟩)
          exact ⟨_,hrep.restore _ hf⟩
        · apply ihS q hq
          intro b hb
          rcases hs b hb with h|⟨h,he⟩
          · exact Or.inl h
          rcases Finset.mem_insert.mp h with rfl|h
          · exact (htop ⟨hb,he⟩).elim
          exact Or.inr ⟨h,he⟩
    refine step p.support p hp fun b hb => ?_
    have := hle b hb
    exact (lt_or_eq_of_le (show d.height b ≤ n by omega)).imp_right (fun e => ⟨hb,e⟩)

end
end PhaseTwo.Manuscript.ClassFunctions
