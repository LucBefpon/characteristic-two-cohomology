import PhaseTwo.ManuscriptSteinbergSelfBinary
import CharTwo.VertexCentralCharacter
import CharTwo.LocalCascadeTorus

/-! # A 2-power element separating finitely many torus weights -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace Centralizer

variable {K : Type} [Field K] {r : ℕ}

/-- A root of unity of sufficiently large 2-power order detects small
nonzero integer exponents. -/
theorem small_power {k : ℕ} {z : Kˣ} (hm : (-1 : Kˣ) ≠ 1)
    (hz : z^(2^k : ℕ) = -1) {d : ℤ} (hd : d.natAbs ≤ k) (he : z^d = 1) : d = 0 := by
  by_contra hn
  have hd' : z^d.natAbs = 1 := by
    rw [← zpow_natCast,Int.natCast_natAbs]
    rcases le_total 0 d with hp|hp
    · rw [abs_of_nonneg hp,he]
    rw [abs_of_nonpos hp,zpow_neg,he,inv_one]
  obtain ⟨e,m,hodd,heq⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hn)
  rw [heq] at hd hd'
  have hle : e ≤ k := (Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ hodd.pos)).trans hd
  have h : (z^(2^k : ℕ))^m = 1 := by
    rw [← pow_mul,show 2^k*m = (2^e*m)*2^(k-e) by
      rw [mul_right_comm,← pow_add,Nat.add_sub_of_le hle],pow_mul,hd',one_pow]
  rw [hz,hodd.neg_one_pow] at h
  exact hm h

theorem binary_point [IsAlgClosed K] (hm : (-1 : Kˣ) ≠ 1) (S : Finset (Lattice r)) :
    ∃ k : ℕ, ∃ t : TorusPoints K r, t^(2^k : ℕ) = 1 ∧
      Set.InjOn (fun a => character a t) (S : Set (Lattice r)) := by
  obtain ⟨v,hv⟩ := Lattice.separates S
  let d (x : Lattice r × Lattice r) := (Lattice.pair x.1 v - Lattice.pair x.2 v).natAbs
  let k := (S ×ˢ S).sup d
  obtain ⟨z,hz⟩ := unit_power ((2^k : ℕ) : ℤ) (by positivity) (-1 : Kˣ)
  rw [zpow_natCast] at hz
  refine ⟨k+1,cocharacter v z,?_,?_⟩
  · rw [← cocharacter_pow,pow_succ,pow_mul,hz,neg_one_sq]
    funext i
    simp [cocharacter]
  intro a ha b hb he
  simp only [character_pair] at he
  apply hv ha hb
  apply sub_eq_zero.mp
  apply small_power hm hz (show d (a,b) ≤ k from Finset.le_sup (f := d) (Finset.mem_product.mpr ⟨ha,hb⟩))
  rw [zpow_sub,he,mul_inv_cancel]

end Centralizer

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
