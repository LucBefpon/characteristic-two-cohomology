import PhaseTwo.ManuscriptLatePfQuadratic

/-! # Corollary 12.2, sparse specializations of the alternating matrix -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}

theorem j_symmetric (i j : Letter n) : sympJ R n i j = sympJ R n j i := by
  have ha := jentry (1:R) i j
  have hb := jentry (1:R) j i
  rw [one_mul] at ha hb
  rw [← ha,← hb]
  exact sum_congr rfl fun _ _ => by ring

theorem j_zero (i : Letter n) : sympJ R n i i = 0 := by
  rcases letter i with he|he
  · rw [he,e_entry,ite_eq_right (e_ne_f _ _)]
  rw [he,f_entry,ite_eq_right (e_ne_f _ _).symm]

theorem j_diff {i j : Letter n} (h : idx i ≠ idx j) : sympJ R n i j = 0 := by
  rcases letter i with he|he
  · rw [he,e_entry,ite_eq_right]
    exact fun e => h (by simpa [idx_f] using congrArg idx e.symm)
  rw [he,f_entry,ite_eq_right]
  exact fun e => h (by simpa [idx_e] using congrArg idx e.symm)

theorem ef_lt (i : Fin n) : e i < f i := by simp [e,f]

theorem same_pair {i j : Letter n} (h : i < j) (he : idx i = idx j) :
    i = e (idx i) ∧ j = f (idx i) := by
  have hj := letter j
  rw [← he] at hj
  rcases letter i with hi|hi <;> rcases hj with hj|hj
  · exact False.elim (h.ne (hi.trans hj.symm))
  · exact ⟨hi,hj⟩
  · exact False.elim (h.not_gt (by simpa only [← hi,← hj] using ef_lt (idx i)))
  exact False.elim (h.ne (hi.trans hj.symm))

def δ (R : Type) [CommRing R] (i j : Letter n) : R := if i = j then 1 else 0

def edge (R : Type) [CommRing R] (i j : Letter n) : Mat n R :=
  Matrix.of fun a b => δ R a i * δ R b j + δ R a j * δ R b i

theorem alt_edge {i j : Letter n} (h : i ≠ j) : Alternating (edge R i j) := by
  constructor
  · intro a b
    simp only [edge,Matrix.of_apply]
    ring
  intro a
  simp only [edge,Matrix.of_apply,δ]
  split_ifs <;> first | (solve | simp) | grind

theorem edge_upper {i j a b : Letter n} (h : i < j) (k : a < b) :
    edge R i j a b = if a = i ∧ b = j then 1 else 0 := by
  simp only [edge,Matrix.of_apply,δ]
  split_ifs <;> first | (solve | simp) | grind

theorem edge_cross {i j a b : Letter n} (h : idx i ≠ idx j) (k : idx a = idx b) :
    edge R i j a b = 0 := by
  simp only [edge,Matrix.of_apply,δ]
  split_ifs <;> first | (solve | simp) | grind

theorem edge_first [CharP R 2] {i j : Letter n} (h : idx i ≠ idx j) :
    scalar (edge R i j) 1 = 0 := by
  rw [first (alt_edge (fun he => h (congrArg idx he)))]
  exact sum_eq_zero fun _ _ => edge_cross h (by rw [idx_e,idx_f])

theorem edge_mul (P : Mat n R) (i j a b : Letter n) :
    (edge R i j * P) a b = δ R a i * P j b + δ R a j * P i b := by
  rw [Matrix.mul_apply]
  simp only [edge,Matrix.of_apply,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  simp [δ,ite_mul]

theorem mul_edge (P : Mat n R) (i j a b : Letter n) :
    (P * edge R i j) a b = P a i * δ R b j + P a j * δ R b i := by
  rw [Matrix.mul_apply]
  simp only [edge,Matrix.of_apply,mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
  simp [δ,mul_ite]

theorem edge_square {i j : Letter n} (h : idx i ≠ idx j) :
    edge R i j * sympJ R n * edge R i j = 0 := by
  ext a b
  rw [mul_edge,edge_mul,edge_mul]
  simp [j_zero,j_diff h,j_diff h.symm]

end
end PhaseTwo.ManuscriptLate.Pf
