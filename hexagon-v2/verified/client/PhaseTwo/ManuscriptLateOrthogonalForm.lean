import PhaseTwo.ManuscriptLatePfaffianZero

/-! # Theorem 12.6, correcting the displacement to an alternating form

Write Q for the split quadratic form on the even-dimensional space.
The term w⊗w allows for the square of the extra coordinate in odd
dimension. On the Lie algebra the correction terms are of order two.
-/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

abbrev Space (n : ℕ) (R : Type) := Slot n → R

def mate (a : Slot n) : Slot n := (a.1,!a.2)

theorem mate_e (i : Fin n) : mate (e i) = f i := rfl
theorem mate_f (i : Fin n) : mate (f i) = e i := rfl
theorem mate_mate (a : Slot n) : mate (mate a) = a := by simp [mate]

def half (x y : Space n R) := ∑ i, x (e i) * y (f i)
def quad (x : Space n R) := half x x
def dual (x : Space n R) : Space n R := x ∘ mate
def dot (x y : Space n R) := ∑ i, x i * y i

theorem polar_half (x y : Space n R) : polar x y = half x y + half y x := by
  unfold polar half
  rw [Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem quad_add (x y : Space n R) : quad (x+y) = quad x + quad y + polar x y := by
  simp only [quad,half,polar,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem quad_smul (c : R) (x : Space n R) : quad (c • x) = c^2 * quad x := by
  simp only [quad,half,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem polar_sum {ι : Type} (s : Finset ι) (x : ι → Space n R) (y : Space n R) :
    polar (∑ i ∈ s, x i) y = ∑ i ∈ s, polar (x i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polar]
  | insert i s hi ih => rw [Finset.sum_insert hi,polar_add,ih,Finset.sum_insert hi]

theorem dot_eq (x y : Space n R) : dot x y = polar x (dual y) := by
  unfold dot
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,polar,dual,Function.comp_apply,mate_e,mate_f]
  apply Finset.sum_congr rfl
  intro i _
  exact add_comm _ _

theorem polar_dual (x y : Space n R) : polar (dual x) (dual y) = polar x y := by
  apply Finset.sum_congr rfl
  intro i _
  exact add_comm _ _

def vec (R : Type) [CommRing R] (a : Slot n) : Space n R := Pi.single a 1

theorem dot_vec (x : Space n R) (a : Slot n) : dot x (vec R a) = x a := by
  simp [dot,vec,Pi.single_apply]

theorem polar_vec (x : Space n R) (a : Slot n) : polar (vec R a) x = x (mate a) := by
  exact (polar_symm _ _).trans ((polar_dual x (vec R a)).symm.trans
    ((dot_eq (dual x) _).symm.trans (dot_vec _ _)))

theorem sum_vec (x : Space n R) : ∑ i, x i • vec R i = x := by
  funext i
  simp [vec,Finset.sum_apply,Pi.single_apply]

def corrected (N : Form n R) (w : Space n R) : Form n R :=
  fun a b => N b (mate a) + half (N a) (N b) + w a * w b

theorem corrected_map (p : R →+* S) (N : Form n R) (w : Space n R) (a b : Slot n) :
    p (corrected N w a b) = corrected (fun i j => p (N i j)) (p ∘ w) a b := by
  simp only [corrected,half,map_add,map_mul,map_sum,Function.comp_apply]

def leading (N : Form n R) : Form n R := fun a b => N b (mate a)

theorem corrected_row (N : Form n R) (w : Space n R) (a : Slot n) :
    corrected N w a = leading N a + (∑ i, N a (e i) • leading N (e i)) + w a • w := by
  funext b
  simp only [corrected,leading,half,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,mate_e]

end
end PhaseTwo.ManuscriptLate.Orthogonal
