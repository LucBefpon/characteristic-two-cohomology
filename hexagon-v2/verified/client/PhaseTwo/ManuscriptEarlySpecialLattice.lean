import PhaseTwo.ManuscriptEarlySpecialCut
import PhaseTwo.ManuscriptEarlySpecialLongest

/-! # The image lattice of an open coordinate permutation -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

theorem letter_sum : ∑ i : I n, letter i = 0 := by
  have he : initial n (n+1) = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => mem_initial.mpr i.isLt)
  simpa only [first,he] using (first_full (n := n))

theorem letter_induction {P : Lattice n → Prop} (h0 : P 0) (hl : ∀ i : I n, P (letter i))
    (ha : ∀ x y, P x → P y → P (x+y)) (hc : ∀ (j : ℤ) x, P x → P (j • x)) (x : Lattice n) :
    P x := by
  rw [← Torus.chartIndex_sum x]
  apply Finset.sum_induction _ _ (fun x y => ha x y) h0
  intro i _
  exact hc (x i) _ (by simpa only [letter,Fin.lastCases_castSucc] using hl i.castSucc)

theorem decompose (c : I n) (x : Lattice n) :
    ∑ i : I n, Lattice.pair x (rootDual i c) • letter i = x := by
  induction x using letter_induction with
  | h0 => simp
  | hl k =>
    simp only [pair_letter,sub_smul,Finset.sum_sub_distrib,← Finset.smul_sum,letter_sum,
      smul_zero,sub_zero]
    simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
  | ha x y hx hy =>
    simp only [add_pair,add_smul,Finset.sum_add_distrib,hx,hy]
  | hc j x h =>
    simp only [smul_pair,mul_smul,← Finset.smul_sum,h]

variable {w : Lattice n ≃ₗ[ℤ] Lattice n} {σ : Equiv.Perm (I n)}
  (hp : ∀ i, w (letter i) = letter (σ i))
include hp

theorem perm_pair (x : Lattice n) (i j : I n) :
    Lattice.pair (w x) (rootDual (σ i) (σ j)) = Lattice.pair x (rootDual i j) := by
  induction x using letter_induction with
  | h0 => simp
  | hl k => simp only [hp,pair_letter,σ.injective.eq_iff]
  | ha x y hx hy => rw [map_add,add_pair,add_pair,hx,hy]
  | hc j x h => rw [map_smul,smul_pair,smul_pair,h]

theorem difference_of_fixed (hs : Ordered σ) {c : I n} (hc : σ c = c)
    {x : Lattice n} (hx : w x = -x) : ∃ y, x = y - w y := by
  let r (i : I n) := Lattice.pair x (rootDual i c)
  let k (i : I n) := max (r i) 0
  have hh (i : I n) : k i - k (σ i) = r i := by
    have h := perm_pair hp x i c
    rw [hx,hc,neg_pair] at h
    change -r (σ i) = r i at h
    unfold k
    omega
  refine ⟨∑ i, k i • letter i,?_⟩
  have he : w (∑ i, k i • letter i) = ∑ i, k (σ i) • letter i := by
    simp only [map_sum,map_smul,hp]
    rw [← Equiv.sum_comp σ (fun i => k i • letter (σ i))]
    simp only [hs.involutive]
  rw [he,← Finset.sum_sub_distrib]
  simp only [← sub_smul,hh]
  exact (decompose c x).symm

theorem included (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] [NeZero n]
    (hs : Ordered σ) (x : Lattice n) : ∃ y, x - w x = y - (data K n).w₀ y := by
  induction x using letter_induction with
  | h0 => exact ⟨0,by simp⟩
  | hl i =>
    by_cases hi : σ i = i
    · exact ⟨0,by rw [hp,hi,map_zero,sub_self,sub_self]⟩
    exact ⟨letter i,by rw [longest_letter,hp,hs.rev hi]⟩
  | ha x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,by rw [map_add,map_add,add_sub_add_comm,hu,hv,add_sub_add_comm]⟩
  | hc j x h =>
    obtain ⟨u,hu⟩ := h
    exact ⟨j • u,by rw [map_smul,map_smul,← smul_sub,← smul_sub,hu]⟩

end
end PhaseTwo.Manuscript.Special
