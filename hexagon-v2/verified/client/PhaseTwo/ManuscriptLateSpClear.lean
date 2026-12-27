import PhaseTwo.ManuscriptLateSpTransvections

/-! # Theorem 12.6, elimination in the symplectic vector representation

First remove one coordinate of each hyperbolic pair. The remaining
coordinates are cleared in order, toward the long simple root.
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

theorem clear_pair {a b : Slot n} {P : Space n K → Prop}
    (hf : ∀ t : K, ∃ g, ∀ x : Space n K, P x →
      P (M.op g x) ∧ M.op g x a = x a + x b*t)
    (hr : ∃ g, ∀ x : Space n K, P x → P (M.op g x) ∧ M.op g x b = x b + x a)
    (x : Space n K) (hx : P x) : ∃ g, P (M.op g x) ∧ M.op g x a = 0 := by
  have h (y : Space n K) (hy : P y) (hb : y b ≠ 0) : ∃ g, P (M.op g y) ∧ M.op g y a = 0 := by
    obtain ⟨g,hg⟩ := hf (y a / y b)
    exact ⟨g,(hg _ hy).1,by rw [(hg _ hy).2,mul_div_cancel₀ _ hb,CharTwo.add_self_eq_zero]⟩
  by_cases ha : x a = 0
  · exact ⟨1,by rw [M.one]; exact ⟨hx,ha⟩⟩
  by_cases hb : x b = 0
  · obtain ⟨g,hg⟩ := hr
    obtain ⟨u,hu⟩ := h _ (hg _ hx).1 (by rw [(hg _ hx).2,hb,zero_add]; exact ha)
    exact ⟨u*g,by rw [M.mul]; exact hu⟩
  exact h _ hx hb

theorem clear_e (h : Elementary M hn) (x : Space n K) :
    ∃ g, ∀ i, M.op g x (e i) = 0 := by
  suffices ∀ s : Finset (Fin n), ∃ g, ∀ i ∈ s, M.op g x (e i) = 0 by
    obtain ⟨g,hg⟩ := this Finset.univ
    exact ⟨g,fun i => hg i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | insert i s hi ih =>
    obtain ⟨g,hg⟩ := ih
    let P : Space n K → Prop := fun y => ∀ j ∈ s, y (e j) = 0
    have he : ∃ u, P (M.op u (M.op g x)) ∧ M.op u (M.op g x) (e i) = 0 := by
      refine clear_pair (b := f i) ?_ ?_ _ hg
      · intro t
        obtain ⟨u,hu⟩ := coordinate_available h (e i) t
        refine ⟨u,fun y hy => ?_⟩
        rw [hu,trans,polar_vec,mate_e]
        constructor
        · intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simp [vec,e,hji,show y (j,false) = 0 from hy j hj]
        simp [vec]
      obtain ⟨u,hu⟩ := coordinate_available h (f i) 1
      refine ⟨u,fun y hy => ?_⟩
      rw [hu,trans,polar_vec,mate_f]
      constructor
      · intro j hj
        simp [vec,e,f,show y (j,false) = 0 from hy j hj]
      simp [vec]
    obtain ⟨u,hu,hi'⟩ := he
    refine ⟨u*g,fun j hj => ?_⟩
    rw [M.mul]
    rcases Finset.mem_insert.mp hj with rfl|hh
    · exact hi'
    exact hu _ hh

theorem positive_available (h : Elementary M hn) :
    ∀ i : Fin n, ∀ x : Space n K, (∀ j, x (e j) = 0) →
      (∀ j < i, x (f j) = 0) → Available M x := by
  refine down_all (P := fun i => ∀ x : Space n K, (∀ j, x (e j) = 0) →
    (∀ j < i, x (f j) = 0) → Available M x) hn ?_ ?_
  · intro x he hf
    let l := finalIndex hn
    have hx : x = x (f l) • vec K (f l) := by
      funext a
      obtain ⟨j,_|_⟩ := a
      · simp [vec,f,show x (j,false) = 0 from he j]
      by_cases hj : j = l
      · subst j; simp [vec,f]
      have hl : l.val = n-1 := rfl
      simp [vec,f,hj,show x (j,true) = 0 from hf j (by change j < l; omega)]
    exact hx.symm ▸ h.lastF.smul (x (f l))
  intro i j hij hj x he hf
  let P : Space n K → Prop := fun y => (∀ k, y (e k) = 0) ∧ ∀ k < i, y (f k) = 0
  have hs {a b : Fin n} (ha : i ≤ a) (y : Space n K) (hy : P y) (t : K) :
      P (exchange (f a) (f b) t y) ∧ exchange (f a) (f b) t y (f a) = y (f a) + y (f b)*t := by
    rw [exchange,mate_f,mate_f,hy.1,zero_mul,zero_smul,add_zero]
    refine ⟨⟨fun k => ?_,fun k hk => ?_⟩,?_⟩
    · simp [vec,f,e,show y (k,false) = 0 from hy.1 k]
    · have hka : k ≠ a := by omega
      simp [vec,f,hka,show y (k,true) = 0 from hy.2 k hk]
    simp [vec]
  have hw : ∃ g, P (M.op g x) ∧ M.op g x (f i) = 0 := by
    refine clear_pair (b := f j) ?_ ?_ _ ⟨he,hf⟩
    · intro t
      obtain ⟨g,hg⟩ := h.forward i j hij t
      exact ⟨g,fun y hy => by rw [hg]; exact hs le_rfl y hy t⟩
    obtain ⟨g,hg⟩ := h.reverse i j hij 1
    exact ⟨g,fun y hy => by rw [hg]; simpa only [mul_one] using hs (b := i) (show i ≤ j by omega) y hy 1⟩
  obtain ⟨g,⟨he',hf'⟩,hg⟩ := hw
  apply Available.back g
  apply hj _ he'
  intro k hk
  by_cases hki : k = i
  · rwa [hki]
  exact hf' k (by omega)

theorem all_available (h : Elementary M hn) (x : Space n K) : Available M x := by
  obtain ⟨g,hg⟩ := clear_e h x
  exact Available.back g (positive_available h (initial hn) _ hg fun j hj =>
    (Nat.not_lt_zero j.val hj).elim)
end
end PhaseTwo.ManuscriptLate.Sp
