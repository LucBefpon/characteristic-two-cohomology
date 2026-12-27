import CharTwo.DegreeTableBridge
import CharTwo.VertexOrbitRankRows
import CharTwo.CascadeDirections

/-! # Opposition orbits and the first odd cohomological degree -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.DegreeTable
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {n : ℕ} {R : CartanSystem n} {ht : HasType d R}
    (red : G.Reductive) (sc : SimplyConnected ht)

def orbitDegree (R : CartanSystem n) (i : Fin n) : ℤ :=
  if R.opp i = i then R.fundDegree i else R.fundDegree i + R.fundDegree (R.opp i)

theorem orbit_sum {c : Fin n → ℕ} (hc : R.DomSelfDual c) :
    (∑ i, (c i : ℤ) * R.fundDegree i) =
    ∑ i ∈ R.repSet, (c i : ℤ) * orbitDegree R i := by
  rw [CartanSystem.repSet,Finset.sum_filter]
  let f := fun i => (c i : ℤ) * R.fundDegree i
  let g := fun i => if i ≤ R.opp i then (c i : ℤ) * orbitDegree R i else 0
  change ∑ i, f i = ∑ i, g i
  suffices h : (∑ i, f i) + (∑ i, f i) = (∑ i, g i) + (∑ i, g i) by omega
  conv_lhs => rhs; rw [← Equiv.sum_comp R.opp f]
  conv_rhs => rhs; rw [← Equiv.sum_comp R.opp g]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [f,g,orbitDegree,R.opp_involutive,hc i]
  rcases lt_trichotomy i (R.opp i) with h|h|h
  · rw [ite_eq_left h.le,ite_eq_right h.ne',ite_eq_right (not_le.mpr h),add_zero,mul_add]
  · simp [← h]
  rw [ite_eq_right (not_le.mpr h),ite_eq_left h.le,ite_eq_right h.ne',zero_add,mul_add,add_comm]

def FirstOdd (G : AffineGroup K A) (q : ℕ) : Prop :=
  Odd q ∧ G.FirstExtq q ≠ ⊥ ∧ G.Hq q ≠ ⊥ ∧
    ∀ j : ℕ, Odd j → j < q → G.FirstExtq j = ⊥ ∧ G.Hq j = ⊥

def OnlyEven (G : AffineGroup K A) : Prop :=
  ∀ j : ℕ, Odd j → G.FirstExtq j = ⊥ ∧ G.Hq j = ⊥

include red sc

theorem fund_nonneg (i : Fin n) : 0 ≤ R.fundDegree i := by
  rw [← sc.degree_omega red,d.degree_sum]
  have hd : d.Dominant (sc.omega i) := (sc.dominant_iff red _).mpr fun j => by
    rw [sc.weightEquiv_omega,unitVec]
    split <;> decide
  exact Finset.sum_nonneg fun b hb => hd b (d.recursion.subset hb)

theorem opp_degree (i : Fin n) : R.fundDegree (R.opp i) = R.fundDegree i := by
  obtain ⟨he,hw⟩ := d.orbit_expansion red
  have h := he.degree_w hw (sc.omega i)
  rw [sc.w₀_omega red] at h
  have hneg (x : F.P) : d.degree (-x) = -d.degree x := neg_pair _ _
  rw [hneg,sc.degree_omega red,sc.degree_omega red,neg_inj] at h
  exact h

theorem odd_node {q : ℕ} (hq : Odd q) (hn : G.FirstExtq q ≠ ⊥) :
    ∃ i, R.opp i = i ∧ Odd (R.fundDegree i) ∧ R.fundDegree i ≤ q := by
  obtain ⟨c,hc,hs⟩ := (sc.ext_degree_support red q).mp hn
  have hodd : Odd (∑ i ∈ R.repSet, (c i : ℤ) * orbitDegree R i) := by
    rw [← orbit_sum hc,hs]
    exact_mod_cast hq
  by_contra hnone
  apply (Int.not_even_iff_odd.mpr hodd)
  apply Finset.even_sum
  intro i _
  rw [orbitDegree,opp_degree red sc]
  split
  · rename_i hi
    by_cases hz : c i = 0
    · simp [hz]
    rcases Int.even_or_odd (R.fundDegree i) with hev|ho
    · exact hev.mul_left _
    have hl : R.fundDegree i ≤ (c i : ℤ) * R.fundDegree i :=
      le_mul_of_one_le_left (fund_nonneg red sc i) (by omega)
    have hm : (c i : ℤ) * R.fundDegree i ≤ q := by
      rw [← hs]
      exact Finset.single_le_sum (f := fun j => (c j : ℤ) * R.fundDegree j)
        (fun j _ => mul_nonneg (by omega) (fund_nonneg red sc j)) (Finset.mem_univ _)
    exact False.elim (hnone ⟨i,hi,ho,hl.trans hm⟩)
  exact (show Even (R.fundDegree i + R.fundDegree i) from ⟨_,rfl⟩).mul_left _

theorem realizes_fixed {i : Fin n} (hi : R.opp i = i) {q : ℕ}
    (he : R.fundDegree i = q) : G.FirstExtq q ≠ ⊥ := by
  apply (sc.ext_degree_support red q).mpr
  refine ⟨fun j => if i = j then 1 else 0,?_,?_⟩
  · intro j
    have hiff : i = R.opp j ↔ i = j := by
      constructor
      · intro h
        exact hi.symm.trans ((congrArg R.opp h).trans (R.opp_involutive j))
      rintro rfl
      exact hi.symm
    simp [hiff]
  rw [Finset.sum_eq_single i]
  · simp [he]
  · intro j _ hne
    simp [Ne.symm hne]
  simp

theorem first_of_min {q : ℕ} (ho : Odd q) {i : Fin n} (hi : R.opp i = i)
    (he : R.fundDegree i = q)
    (hmin : ∀ j : Fin n, R.opp j = j → Odd (R.fundDegree j) → (q : ℤ) ≤ R.fundDegree j) :
    FirstOdd G q := by
  have hx := realizes_fixed red sc hi he
  refine ⟨ho,hx,fun hz => hx ((Data.parity_zero_iff G q).mpr hz),?_⟩
  intro j hj hjq
  have hz : G.FirstExtq j = ⊥ := by
    by_contra h
    obtain ⟨k,hk,ho',hle⟩ := odd_node red sc hj h
    have := hmin k hk ho'
    omega
  exact ⟨hz,(Data.parity_zero_iff G j).mp hz⟩

theorem even_of_fixed (he : ∀ i, R.opp i = i → Even (R.fundDegree i)) : OnlyEven G := by
  intro j hj
  have hz : G.FirstExtq j = ⊥ := by
    by_contra h
    obtain ⟨k,hk,ho,_⟩ := odd_node red sc hj h
    exact Int.not_even_iff_odd.mpr ho (he k hk)
  exact ⟨hz,(Data.parity_zero_iff G j).mp hz⟩

end
end PhaseTwo.ManuscriptDegrees
