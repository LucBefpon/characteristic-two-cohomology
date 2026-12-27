import SpinCliffordMatrix

/-!
# Extending hyperbolic pairs and calculating their centralizer

Every such family in an associative R-algebra is the image of the explicit
matrices under a unique algebra map. Their commutant is scalar on every
commutative base.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {n : ℕ} {R A : Type} [CommRing R] [Ring A] [Algebra R A]

namespace Pairs
variable (a : Pairs n A)

def expand (M : Mat n R) := ∑ x, ∑ y, M x y • a.word x y

theorem expand_one : a.expand (1 : Mat n R) = 1 := by
  simp [expand,Matrix.one_apply,ite_smul,word_sum]

theorem expand_add (M N : Mat n R) : a.expand (M+N) = a.expand M + a.expand N := by
  simp only [expand,Matrix.add_apply,add_smul,Finset.sum_add_distrib]

theorem expand_smul (r : R) (M : Mat n R) : a.expand (r • M) = r • a.expand M := by
  simp only [expand,Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem expand_mul (M N : Mat n R) : a.expand (M*N) = a.expand M * a.expand N := by
  have hw (x y : Bits n) : a.word x y * a.expand N = ∑ z, N y z • a.word x z := by
    rw [expand,Finset.mul_sum,Finset.sum_eq_single y]
    · simp only [Finset.mul_sum,mul_smul_comm,word_mul,ite_true]
    · intro z _ hz
      simp [Finset.mul_sum,word_mul,Ne.symm hz]
    simp
  rw [expand,expand,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  simp only [smul_mul_assoc,hw,Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
  rw [Finset.sum_comm]

def lift (R : Type) [CommRing R] [Algebra R A] : Mat n R →ₐ[R] A where
  toFun := a.expand
  map_one' := a.expand_one
  map_zero' := by simp [expand]
  map_add' := a.expand_add
  map_mul' := a.expand_mul
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one,a.expand_smul,a.expand_one,
    Algebra.algebraMap_eq_smul_one]

theorem lift_gamma (R : Type) [CommRing R] [Algebra R A] (i : Fin n) (b : Bool) :
    a.lift R (gamma R i b) = a.op i b := by
  change a.expand (gamma R i b) = _
  rw [expand,Finset.sum_comm,← mul_one (a.op i b),← a.word_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [a.op_word,Finset.sum_eq_single (flip i x)]
  · cases hx : x i <;> cases b <;> simp [gamma,hx]
  · intro y _ hy
    have h : flip i y ≠ x := fun e => hy (by rw [← e,flip_flip])
    simp [gamma,h]
  simp

theorem lift_unique (p : Mat n R →ₐ[R] A) (h : ∀ i b, p (gamma R i b) = a.op i b) :
    p = a.lift R := by
  apply AlgHom.ext
  intro M
  let U : Subalgebra R (Mat n R) := AlgHom.equalizer p (a.lift R)
  exact generated U (fun i b => (h i b).trans (a.lift_gamma R i b).symm) M

end Pairs

theorem scalar_injective (n : ℕ) (R : Type) [CommRing R] :
    Function.Injective (fun r : R => r • (1 : Mat n R)) := by
  intro r s h
  let x : Bits n := fun _ => false
  simpa only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using
    congrArg (fun m : Mat n R => m x x) h

theorem centralizer (M : Mat n R) (h : ∀ i b, Commute M (gamma R i b)) :
    ∃! r : R, M = r • (1 : Mat n R) := by
  let U : Subalgebra R (Mat n R) :=
    { carrier := {N | Commute M N}
      mul_mem' := fun h₁ h₂ => Commute.mul_right h₁ h₂
      add_mem' := fun h₁ h₂ => Commute.add_right h₁ h₂
      algebraMap_mem' := fun x => (Algebra.commutes x M).symm }
  have hc (N : Mat n R) : M * N = N * M := generated U h N
  let z : Bits n := fun _ => false
  have he : M = M z z • (1 : Mat n R) := by
    ext i j
    have ha := congrArg (fun m : Mat n R => m i z) (hc (Matrix.single j z 1))
    rw [Matrix.mul_single_apply_same,mul_one] at ha
    by_cases hij : i = j
    · subst j
      rw [Matrix.single_mul_apply_same,one_mul] at ha
      rw [ha,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hij] at ha
    rw [ha,Matrix.smul_apply,Matrix.one_apply_ne hij,smul_zero]
  exact ⟨M z z,he,fun r hr => scalar_injective n R (hr.symm.trans he)⟩

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
