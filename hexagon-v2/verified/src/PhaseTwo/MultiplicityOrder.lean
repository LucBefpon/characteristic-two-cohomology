import PhaseTwo.MultiplicityDescent
import CharTwo.LocalChain

/-!
# The degree bounds the length of every prime chain

The strict drop result at each step would force the length function
at the last prime to be eventually zero if a chain were too long.
-/
namespace PhaseTwo.Multiplicity
open CharTwo Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {m I J : Ideal R} {d n : ℕ} {a b : R}

variable [Algebra.FiniteType K R]

theorem Rational.section_positive (h : Rational K m) (hm : m ≠ ⊤) (hi : I ≤ m) :
    ¬ Reaches (sectionLengths K m I) 0 0 := by
  rintro ⟨N,hN⟩
  let := h.section_finite I (N+1)
  have hp : I ⊔ m^(N+1) ≠ ⊤ :=
    ne_top_of_le_ne_top hm (sup_le hi (Ideal.pow_le_self N.succ_ne_zero))
  let : Nontrivial (R ⧸ I ⊔ m^(N+1)) := Ideal.Quotient.nontrivial_iff.mpr hp
  have he := hN (N+1) N.le_succ
  have ht : 0 < finrank K (R ⧸ I ⊔ m^(N+1)) := Module.finrank_pos
  exact ht.ne' (Int.ofNat_inj.mp he)

theorem Rational.section_bound (h : Rational K m) (hm : m ≠ ⊤)
    (p : Fin (n+1) → PrimeSpectrum R) (hp : StrictMono p)
    (hle : ∀ i, (p i).asIdeal ≤ m)
    (hg : Reaches (sectionLengths K m (p 0).asIdeal) d 0) : n < d := by
  induction n generalizing d with
  | zero =>
    exact Nat.pos_of_ne_zero fun e => h.section_positive hm (hle 0) (e ▸ hg)
  | succ n ih =>
    cases d with
    | zero => exact False.elim (h.section_positive hm (hle 0) hg)
    | succ d =>
      apply Nat.succ_lt_succ
      refine ih (p ∘ Fin.succ) (hp.comp Fin.strictMono_succ) (fun i => hle i.succ) ?_
      have hlt : (p 0).asIdeal < (p (Fin.succ 0)).asIdeal := hp (by simp)
      exact h.section_drop (p 0).isPrime hlt hg

theorem HasMultiplicity.dimension_le [hm : m.IsMaximal] (h : Rational K m) {e : ℕ}
    (hg : HasMultiplicity K m d e) :
    ringKrullDim (Localization.AtPrime m) ≤ ↑d := by
  unfold ringKrullDim Order.krullDim
  apply iSup_le
  intro p
  obtain ⟨q,hq,hqm⟩ := (Local.le_at_dim_iff m (n := p.length)).mp
    (Order.le_krullDim_iff.mpr ⟨p,rfl⟩)
  have hlo : Reaches (sectionLengths K m ⊥) (d+1) 0 := by
    rw [sectionLengths_bot]
    exact hg.2.next
  have he := h.section_bound hm.ne_top q.toFun q.strictMono
    (fun i => (show (q i).asIdeal ≤ q.last.asIdeal from q.strictMono.monotone
      (Fin.le_last i)).trans hqm) (h.section_inherit bot_le hlo)
  rw [hq] at he
  exact Nat.cast_le.mpr (Nat.le_of_lt_succ he)

end
end PhaseTwo.Multiplicity
