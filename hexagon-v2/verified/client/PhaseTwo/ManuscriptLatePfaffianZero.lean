import PhaseTwo.ManuscriptLatePfaffian

/-! # Theorem 12.6, the contraction vanishes on an isotropic alternating form

Eliminate a pair of rows using their exterior product. The new rows
remain in the original isotropic row space. No rank bound or choice of
symplectic basis for that subspace is needed.
-/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

theorem polar_symm (x y : Slot n → R) : polar x y = polar y x := by
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem polar_smul (c : R) (x y : Slot n → R) : polar (c • x) y = c * polar x y := by
  simp only [polar,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem polar_add (x y z : Slot n → R) : polar (x+y) z = polar x z + polar y z := by
  simp only [polar,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [CharP K 2] {P : Form n K} {a b : Slot n}

def eliminate (P : Form n K) (a b : Slot n) : Form n K :=
  P a b • P + wedge (P a) (P b)

omit [CharP K 2] in
theorem eliminate_row (P : Form n K) (a b i : Slot n) :
    eliminate P a b i = P a b • P i + (P a i • P b + P b i • P a) := by
  funext j
  simp [eliminate,wedge,mul_comm]

theorem alternating_eliminate (h : Alternating P) (a b : Slot n) :
    Alternating (eliminate P a b) := by
  constructor
  · intro i j
    simp only [eliminate,wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [h.symm i j,add_comm (P a i * _)]
  intro i
  simp only [eliminate,wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.diag,
    mul_zero,CharTwo.add_self_eq_zero]

omit [CharP K 2] in
theorem isotropic_eliminate (h : ∀ i j, polar (P i) (P j) = 0) (a b i j : Slot n) :
    polar (eliminate P a b i) (eliminate P a b j) = 0 := by
  have he (v : Slot n) : polar (P v) (eliminate P a b j) = 0 := by
    rw [polar_symm,eliminate_row]
    simp only [polar_add,polar_smul,h,mul_zero,add_zero]
  rw [eliminate_row P a b i]
  simp only [polar_add,polar_smul,he,mul_zero,add_zero]

open scoped Classical in
def support (P : Form n K) : Finset (Slot n) := Finset.univ.filter (fun i => P i ≠ 0)

omit [CharP K 2] in
theorem support_iff (P : Form n K) (i : Slot n) : i ∈ support P ↔ P i ≠ 0 := by
  classical
  simp [support]

theorem smaller (h : Alternating P) (hn : P a b ≠ 0) : support (eliminate P a b) ⊂ support P := by
  constructor
  · intro i hi
    rw [support_iff] at hi ⊢
    intro hz
    have he (j : Slot n) : P j i = 0 := (h.symm _ _).trans (congrFun hz j)
    exact hi (by rw [eliminate_row,hz,he,he,smul_zero,zero_smul,zero_smul,add_zero,add_zero])
  intro hle
  have ha : a ∈ support P := (support_iff _ _).mpr (fun h => hn (congrFun h b))
  apply (support_iff _ _).mp (hle ha)
  funext j
  simp only [eliminate,wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.diag,
    zero_mul,zero_add,h.symm b a,mul_comm (P a j) (P a b),CharTwo.add_self_eq_zero]
  rfl

theorem contraction_zero {P : Form n K} (h : Alternating P) (hp : ∀ i j, polar (P i) (P j) = 0) :
    contraction P = 0 := by
  by_cases hall : ∀ a b, P a b = 0
  · simp [contraction,term,hall]
  push Not at hall
  obtain ⟨a,b,hn⟩ := hall
  have he := contraction_zero (alternating_eliminate h a b) (isotropic_eliminate hp a b)
  rw [eliminate,contraction_add h _ _ _ (hp a b) (fun i => hp i b)] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn)
termination_by (support P).card
decreasing_by exact Finset.card_lt_card (smaller h hn)

end
end PhaseTwo.ManuscriptLate.Orthogonal
