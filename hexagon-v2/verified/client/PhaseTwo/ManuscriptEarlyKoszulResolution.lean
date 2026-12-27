import PhaseTwo.ManuscriptEarlyKoszulShifts

/-! # Graded free resolutions and specialization at the augmentation -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B : Type} [Field K] [CommRing B] {H : ℤ → B → Prop}

/-- The term in homological degree zero is a single copy of the ring.
Differential number n maps the free term n+1 to the free term n.
The two equivalences express exactness, including the augmentation. -/
structure Resolution (ε : B →+* K) (H : ℤ → B → Prop) where
  term : ℕ → Shifts
  start : Unique (term 0).idx
  weight (i) : (term 0).wt i = 0
  d (n) : (term (n+1)).idx → (term n).idx → B
  graded (n) : Shifts.Graded H (term (n+1)) (term n) (d n)
  exact_zero (x) : (∀ i, ε (x i) = 0) ↔ ∃ y, action (d 0) B y = x
  exact_succ (n) (x) : action (d n) B x = 0 ↔ ∃ y, action (d (n+1)) B y = x

variable {ε : B →+* K}

namespace Resolution
variable (P : Resolution ε H)

abbrev diff (n : ℕ) := action (P.d n) B

theorem complex (n : ℕ) (y) : P.diff n (P.diff (n+1) y) = 0 :=
  (P.exact_succ n _).mpr ⟨y,rfl⟩

theorem augmented (y) (i) : ε (P.diff 0 y i) = 0 := (P.exact_zero _).mpr ⟨y,rfl⟩ i

def reduced (n : ℕ) := action (fun i j => ε (P.d n i j)) K

theorem reduced_eval (n : ℕ) (x) : P.reduced n (ε ∘ x) = ε ∘ P.diff n x := by
  funext i
  simp only [reduced,diff,action_apply,Function.comp_apply,smul_eq_mul,map_sum,map_mul]

theorem column (n : ℕ) (i) :
    P.diff n (Pi.single i 1) = P.d n i := by
  funext j
  rw [action_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,smul_eq_mul,mul_one]
  · intro k _ hk;rw [Pi.single_eq_of_ne hk,smul_zero]

theorem reduced_complex (n : ℕ) (x) : P.reduced n (P.reduced (n+1) x) = 0 := by
  let v (i j) := ε (P.d n i j)
  let w (i j) := ε (P.d (n+1) i j)
  change action v K (action w K x) = _
  rw [action_comp]
  have h (i) : action v K (w i) = 0 := by
    change P.reduced n (ε ∘ P.d (n+1) i) = _
    rw [P.reduced_eval,← P.column (n+1),P.complex]
    exact funext fun _ => map_zero _
  funext i
  simp only [action_apply,h,Pi.zero_apply,zero_smul,Finset.sum_const_zero]

/-- Homology with coefficients in the residue field. -/
def kernel : (n : ℕ) → Submodule K ((P.term n).idx → K)
  | 0 => ⊤
  | n+1 => LinearMap.ker (P.reduced n)

theorem boundary_le (n : ℕ) : LinearMap.range (P.reduced n) ≤ P.kernel n := by
  cases n with
  | zero => exact le_top
  | succ n =>
    rintro _ ⟨x,rfl⟩
    exact P.reduced_complex n x

def Tor (n : ℕ) :=
  (P.kernel n) ⧸ ((LinearMap.range (P.reduced n)).comap (P.kernel n).subtype)

/-- A nonzero class represented in a single internal degree. -/
def Supported (n : ℕ) (p : ℤ) : Prop :=
  ∃ x ∈ P.kernel n, (∀ i, x i ≠ 0 → (P.term n).wt i = p) ∧ x ∉ LinearMap.range (P.reduced n)

end Resolution

end
end PhaseTwo.Manuscript.Koszul
