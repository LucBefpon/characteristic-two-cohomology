import PhaseTwo.ManuscriptLateMinors
import PhaseTwo.ManuscriptLateExteriorPair
import PhaseTwo.ManuscriptLateSymplecticStandard

/-! # Proposition 12.1, the exterior equation of isotropy -/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}

abbrev Letter (n : ℕ) := Fin (2*n)
abbrev Col (n : ℕ) := Finset (Letter n)

def e (i : Fin n) : Letter n := ⟨2*i.val,by omega⟩
def f (i : Fin n) : Letter n := ⟨2*i.val+1,by omega⟩
def idx (a : Letter n) : Fin n := ⟨a.val/2,by omega⟩

theorem idx_e (i : Fin n) : idx (e i) = i := by apply Fin.ext; simp only [idx,e]; omega
theorem idx_f (i : Fin n) : idx (f i) = i := by apply Fin.ext; simp only [idx,f]; omega
theorem e_ne_f (i j : Fin n) : e i ≠ f j := by simp only [e,f,ne_eq,Fin.ext_iff]; omega

theorem letter (a : Letter n) : a = e (idx a) ∨ a = f (idx a) := by
  simp only [idx,e,f,Fin.ext_iff]
  omega

theorem sum_pair (g : Letter n → R) : ∑ a, g a = ∑ i, (g (e i) + g (f i)) := by
  let j (b : Fin n × Bool) := if b.2 then e b.1 else f b.1
  have h : ∑ b : Fin n × Bool, g (j b) = ∑ a, g a := by
    apply sum_bij (fun b _ => j b) (fun _ _ => mem_univ _)
    · rintro ⟨i,_|_⟩ _ ⟨k,_|_⟩ _ he
      · have hh := congrArg idx (show f i = f k from he)
        rw [idx_f,idx_f] at hh
        rw [hh]
      · exact (e_ne_f k i he.symm).elim
      · exact (e_ne_f i k he).elim
      have hh := congrArg idx (show e i = e k from he)
      rw [idx_e,idx_e] at hh
      rw [hh]
    · intro a _
      rcases letter a with h|h
      · exact ⟨(idx a,true),mem_univ _,h.symm⟩
      exact ⟨(idx a,false),mem_univ _,h.symm⟩
    intro _ _
    rfl
  rw [← h,Fintype.sum_prod_type]
  simp [j]

omit [DecidableEq α] in
theorem form_entry (Y : Matrix (Letter n) α R) (i j : α) :
    (Y.transpose * sympJ R n * Y) i j =
      ∑ k, (Y (e k) i * Y (f k) j + Y (f k) i * Y (e k) j) := by
  have he (a : Letter n) (k : Fin n) : sympJ R n a (e k) = if a = f k then 1 else 0 := by
    simp only [sympJ,blockAlt,Matrix.of_apply,e,f,ne_eq,Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  have hf (a : Letter n) (k : Fin n) : sympJ R n a (f k) = if a = e k then 1 else 0 := by
    simp only [sympJ,blockAlt,Matrix.of_apply,e,f,ne_eq,Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  rw [Matrix.mul_apply,sum_pair]
  apply sum_congr rfl
  intro k _
  simp [Matrix.mul_apply,he,hf,add_comm]

theorem pair_entry (g h : α → R) {a b : α} (hab : a ≠ b) :
    (Grass.pair g h).atSet {a,b} = g a*h b + g b*h a := by
  simp [Grass.pair,laplace,hab,Ne.symm hab,line_apply]

theorem isotropic (Y : Matrix (Letter n) α R) (h : Y.transpose * sympJ R n * Y = 0) :
    ∑ k, Grass.pair (Y (e k)) (Y (f k)) = 0 := by
  ext s
  rw [Grass.sum,Grass.zero]
  by_cases hs : s.card = 2
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hs
    have he := form_entry Y a b
    rw [h,Matrix.zero_apply] at he
    refine Eq.trans (sum_congr rfl fun k _ => ?_) he.symm
    rw [pair_entry _ _ hab,mul_comm (Y (e k) b)]
  apply sum_eq_zero
  intro k _
  rw [Grass.pair,laplace]
  apply sum_eq_zero
  intro j hj
  have hh : (s.erase j).card ≠ 1 := by rw [card_erase_of_mem hj]; omega
  rw [line_apply,ite_eq_right hh,mul_zero]

end
end PhaseTwo.ManuscriptLate.Minors
