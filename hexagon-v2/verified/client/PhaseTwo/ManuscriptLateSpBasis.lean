import PhaseTwo.ManuscriptLateSpClear

/-! # Theorem 12.6, transitivity on ordered symplectic bases

Correct one column at a time. A correction fixes all columns already
agreed upon. When the two columns pair to zero, a vector pairing with
both is obtained from their symplectic partners.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.AffineGroup
open Orthogonal
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {M : Model G n} {hn : 0 < n}
variable [CharP K 2]

theorem polar_self (v : Space n K) : polar v v = 0 := by
  rw [polar_half,CharTwo.add_self_eq_zero]

variable {Y : Slot n → Space n K} {s : Finset (Slot n)} {v w : Space n K}

theorem send (h : Elementary M hn) (hp : polar v w ≠ 0)
    (he : ∀ i ∈ s, polar v (Y i) = polar w (Y i)) :
    ∃ g, M.op g v = w ∧ ∀ i ∈ s, M.op g (Y i) = Y i := by
  obtain ⟨g,hg⟩ := all_available h (v+w) (polar v w)⁻¹
  refine ⟨g,?_,fun i hi => ?_⟩
  · rw [hg,trans,polar_add,polar_self,zero_add,polar_symm w,mul_inv_cancel₀ hp,
      one_smul,← add_assoc,twice K,zero_add]
  rw [hg,trans,polar_add,he i hi,CharTwo.add_self_eq_zero,zero_mul,zero_smul,add_zero]

theorem send_any (h : Elementary M hn)
    (he : ∀ i ∈ s, polar v (Y i) = polar w (Y i))
    {u z : Space n K} (hu : polar u v = 1) (hz : polar z w = 1)
    (hu' : ∀ i ∈ s, polar u (Y i) = 0) (hz' : ∀ i ∈ s, polar z (Y i) = 0) :
    ∃ g, M.op g v = w ∧ ∀ i ∈ s, M.op g (Y i) = Y i := by
  by_cases h' : polar v w = 0
  swap
  · exact send h h' he
  have ha : ∃ a, polar a v ≠ 0 ∧ polar a w ≠ 0 ∧ ∀ i ∈ s, polar a (Y i) = 0 := by
    by_cases hw : polar u w = 0
    swap
    · exact ⟨u,by rw [hu]; exact one_ne_zero,hw,hu'⟩
    by_cases hv : polar z v = 0
    swap
    · exact ⟨z,hv,by rw [hz]; exact one_ne_zero,hz'⟩
    exact ⟨u+z,by rw [polar_add,hu,hv,add_zero]; exact one_ne_zero,
      by rw [polar_add,hw,hz,zero_add]; exact one_ne_zero,
      fun i hi => by rw [polar_add,hu' _ hi,hz' _ hi,add_zero]⟩
  obtain ⟨a,hv,hw,h₀⟩ := ha
  have h₁ : polar v (v+a) ≠ 0 := by rw [polar_symm,polar_add,polar_self,zero_add]; exact hv
  have h₂ : polar (v+a) w ≠ 0 := by rw [polar_add,h',zero_add]; exact hw
  obtain ⟨g,hg,hg'⟩ := send (Y := Y) (s := s) h h₁ fun i hi => by rw [polar_add,h₀ _ hi,add_zero]
  obtain ⟨k,hk,hk'⟩ := send (Y := Y) (s := s) h h₂ fun i hi => by rw [polar_add,h₀ _ hi,add_zero,he _ hi]
  exact ⟨k*g,by rw [M.mul,hg,hk],fun i hi => by rw [M.mul,hg' i hi,hk' i hi]⟩

theorem realizes (h : Elementary M hn)
    (hY : ∀ a b, polar (Y a) (Y b) = polar (vec K a) (vec K b)) :
    ∃ g, ∀ i, M.op g (vec K i) = Y i := by
  suffices ∀ s : Finset (Slot n), ∃ g, ∀ i ∈ s, M.op g (vec K i) = Y i by
    obtain ⟨g,hg⟩ := this Finset.univ
    exact ⟨g,fun i => hg i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | insert a s ha ih =>
    obtain ⟨g,hg⟩ := ih
    have hh (i) (hi : i ∈ s) : polar (M.op g (vec K a)) (Y i) = polar (Y a) (Y i) := by
      rw [hY,← hg i hi,M.symplectic]
    have hm : polar (vec K (mate a)) (vec K a) = 1 := by rw [polar_vec,mate_mate]; simp [vec]
    have hn' (i) (hi : i ∈ s) : polar (vec K (mate a)) (vec K i) = 0 := by
      rw [polar_vec,mate_mate]
      exact Pi.single_eq_of_ne (show a ≠ i from fun h => ha (h.symm ▸ hi)) _
    obtain ⟨k,hk,hk'⟩ := send_any h hh
      ((M.symplectic g (vec K (mate a)) _).trans hm) ((hY (mate a) a).trans hm)
      (fun i hi => by rw [← hg i hi,M.symplectic,hn' i hi])
      (fun i hi => by rw [hY,hn' i hi])
    refine ⟨k*g,fun i hi => ?_⟩
    rw [M.mul]
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hk
    rw [hg i hi,hk' i hi]
end
end PhaseTwo.ManuscriptLate.Sp
