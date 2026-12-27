import PhaseTwo.ManuscriptLatePfLaplace

/-! # Proposition 12.1, exterior construction of the Pfaffian vector -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}

variable [CharP R 2]

theorem lower_onepair (i : α) (f g : α → R) :
    lower i (Grass.pair f g) = line (fun j => f i * g j + g i * f j) := by
  have hh : lower i (Grass.pair f g) = C (f i) * line g + C (g i) * line f := by
    simpa only [mul_one,lower_one,mul_zero,add_zero] using lower_pair i f g 1
  rw [hh,line_mul,line_mul,line_add]

theorem lower_sum_pairs {ι : Type} (s : Finset ι) (f g : ι → α → R) (i : α) :
    lower i (∑ k ∈ s, Grass.pair (f k) (g k)) =
      line (fun j => ∑ k ∈ s, (f k i*g k j + g k i*f k j)) := by
  rw [lower_sum]
  simp only [lower_onepair]
  rw [line_sum]

section Vector
variable {ι : Type} [LinearOrder ι] [Fintype ι] {P : Matrix ι ι R}

def rowAbove (P : Matrix ι ι R) (i j : ι) : R := if i < j then P i j else 0

def basisVec (i : ι) : ι → R := Pi.single i 1

def vector (P : Matrix ι ι R) : Grass ι R :=
  ∏ i, (1 + Grass.pair (basisVec i) (rowAbove P i))

omit [CharP R 2] in
theorem vector_empty (P : Matrix ι ι R) : (vector P).atSet ∅ = 1 :=
  factors_empty basisVec (rowAbove P) univ

theorem vector_solves (h : Alternating P) : Solves P (vector P) := by
  intro i
  rw [vector,lower_factors,lower_sum_pairs]
  refine congrArg (· * _) (single_line _ _ fun j => ?_)
  simp only [sum_add_distrib,basisVec,Pi.single_apply,ite_mul,mul_ite,one_mul,zero_mul,mul_one,
    mul_zero,sum_ite_eq,mem_univ,ite_true]
  unfold rowAbove
  rcases lt_trichotomy i j with hl|rfl|hl
  · rw [ite_eq_left hl,ite_eq_right hl.not_gt,add_zero]
  · simp [h.diag]
  rw [ite_eq_right hl.not_gt,ite_eq_left hl,zero_add,h.symm]

theorem vector_map (h : Alternating P) (φ : R →+* S) [CharP S 2] (s : Finset ι) :
    φ ((vector P).atSet s) = (vector (P.map φ)).atSet s := by
  have hp : Alternating (P.map φ) := by
    constructor
    · intro i j
      rw [Matrix.map_apply,h.symm,Matrix.map_apply]
    intro i
    rw [Matrix.map_apply,h.diag,map_zero]
  have he := ((vector_solves h).map φ).unique (vector_solves hp)
    (by change φ ((vector P).atSet ∅) = _; rw [vector_empty,vector_empty,map_one])
  exact congrArg (fun W => W.atSet s) he

theorem two (h : Alternating P) {i j : ι} (hne : i ≠ j) :
    (vector P).atSet {i,j} = P i j := by
  rw [(vector_solves h).expand _ (by simpa using hne),sum_singleton,erase_singleton,vector_empty,mul_one]

end Vector
end
end PhaseTwo.ManuscriptLate.Pf
