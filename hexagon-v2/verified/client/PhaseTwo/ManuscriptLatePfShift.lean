import PhaseTwo.ManuscriptLatePfRecursion

/-! # Proposition 12.1, adding the indeterminate times the symplectic form -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}

theorem e_inj {i j : Fin n} : e i = e j ↔ i = j :=
  ⟨fun he => by simpa [idx_e] using congrArg idx he,congrArg _⟩

theorem f_inj {i j : Fin n} : f i = f j ↔ i = j :=
  ⟨fun he => by simpa [idx_f] using congrArg idx he,congrArg _⟩

def jsum (t : R) (k : Fin n) : Grass (Letter n) R :=
  Grass.pair (Pi.single (e k) t) (Pi.single (f k) 1)

theorem jentry (t : R) (a b : Letter n) :
    (∑ k : Fin n, ((Pi.single (e k) t : Letter n → R) a * (Pi.single (f k) 1 : Letter n → R) b +
       (Pi.single (f k) 1 : Letter n → R) a * (Pi.single (e k) t : Letter n → R) b)) = t * sympJ R n a b := by
  have hx (i j : Fin n) : f i ≠ e j := (e_ne_f _ _).symm
  rcases letter a with he|he
  · rw [he,e_entry,sum_eq_single_of_mem (idx a) (mem_univ _)]
    · simp [Pi.single_apply,e_ne_f,mul_ite]
    intro j _ hj
    simp [Pi.single_apply,e_inj,e_ne_f,hj.symm]
  rw [he,f_entry,sum_eq_single_of_mem (idx a) (mem_univ _)]
  · simp [Pi.single_apply,hx,mul_ite]
  intro j _ hj
  simp [Pi.single_apply,f_inj,hx,hj.symm]

theorem jalt (t : R) (h : Alternating P) : Alternating (t • sympJ R n + P) := by
  have hs (i j : Letter n) : sympJ R n i j = sympJ R n j i := by
    have hh := jentry (1:R) i j
    have hk := jentry (1:R) j i
    rw [one_mul] at hh hk
    rw [← hh,← hk]
    exact sum_congr rfl fun _ _ => by ring
  constructor
  · intro i j
    simp only [Matrix.add_apply,Matrix.smul_apply,hs i j,h.symm i j]
  intro i
  have hd : sympJ R n i i = 0 := by
    rcases letter i with he|he
    · rw [he,e_entry,ite_eq_right (e_ne_f _ _)]
    rw [he,f_entry,ite_eq_right (e_ne_f _ _).symm]
  simp [h.diag,hd]

variable [CharP R 2]

theorem lower_prod_mul {ι : Type} [DecidableEq ι] (f g : ι → α → R)
    (s : Finset ι) (i : α) (X : Grass α R) :
    lower i ((∏ k ∈ s, (1 + Grass.pair (f k) (g k))) * X) =
      lower i (∑ k ∈ s, Grass.pair (f k) (g k)) *
        ((∏ k ∈ s, (1 + Grass.pair (f k) (g k))) * X) +
      (∏ k ∈ s, (1 + Grass.pair (f k) (g k))) * lower i X := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,lower_zero,zero_mul,zero_add,one_mul,one_mul]
  | insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj,mul_assoc,lower_factor,ih,lower_add]
    ring

theorem shifted (h : Alternating P) (t : R) :
    vector (t • sympJ R n + P) = (∏ k, (1 + jsum t k)) * vector P := by
  apply (vector_solves (jalt t h)).unique
  · intro i
    unfold jsum
    rw [lower_prod_mul,lower_sum_pairs,(vector_solves h) i]
    simp only [jentry]
    rw [mul_left_comm _ (line (P i)),← add_mul,line_add]
    rfl
  rw [vector_empty,at_empty,vector_empty,mul_one]
  exact (factors_empty (fun k => Pi.single (e k) t) (fun k => Pi.single (f k) 1) univ).symm

end
end PhaseTwo.ManuscriptLate.Pf
