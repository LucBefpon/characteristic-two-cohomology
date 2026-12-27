import PhaseTwo.ManuscriptLateSmallDifferential

/-! # Corollary 12.4, central scalars in the kernel of the tensor maps -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}

theorem scalar_sq (g : Sp.Mat s R) (i j : Letter s) (hij : sympJ R s i j = 1)
    {u : R} (hu : g.val = u • (1 : M s R)) : u^2 = 1 := by
  have h := g.property
  rw [hu,Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,one_mul,Matrix.mul_smul,
    mul_one,smul_smul] at h
  have k := congrArg (fun m : M s R => m i j) h
  rw [Matrix.smul_apply,smul_eq_mul,hij,mul_one] at k
  exact (pow_two u).trans k

theorem scalar_unique (i : Letter s) {a b : R}
    (h : a • (1 : M s R) = b • (1 : M s R)) : a = b := by
  have he := congrArg (fun m : M s R => m i i) h
  simpa only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using he

def scalar (s : ℕ) (u : R) (h : u ^ 2 = 1) : Sp.Mat s R := by
  refine ⟨u • (1 : M s R),?_⟩
  rw [Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,one_mul,Matrix.mul_smul,
    mul_one,smul_smul,← pow_two,h,one_smul]

theorem scalar_central (g : Sp.Mat s R) (u : R) (h : u^2 = 1) :
    Commute (scalar s u h) g := by
  apply Subtype.ext
  rw [Sp.Mat.mul,Sp.Mat.mul]
  change (u • (1 : M s R)) * g.val = g.val * (u • (1 : M s R))
  rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]

theorem scalar_trivial (u : R) (h : u ^ 2 = 1) (P : M s R) :
    (u • (1 : M s R)) * P * (u • (1 : M s R)).transpose = P := by
  rw [Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,one_mul,Matrix.mul_smul,
    mul_one,smul_smul,← pow_two,h,one_smul]

theorem commute (g h : Sp.Mat s R) (P : M s R) (he : P = g.val * P * h.val.transpose) :
    g.val * (P * sympJ R s) = (P * sympJ R s) * h.val := by
  calc
    _ = g.val * (P * (h.val.transpose * sympJ R s * h.val)) := by rw [h.property]
    _ = _ := by
      simp only [← mul_assoc]
      rw [← he]

theorem scalar_two (g : Sp.Mat 1 R) (h : ∀ x, three x = g.val * three x * g.val.transpose) :
    ∃! u : R, u^2 = 1 ∧ g.val = u • (1 : M 1 R) := by
  let x : Space 1 false R := Sum.elim ![1,0] (fun _ => 0)
  let y : Space 1 false R := Sum.elim ![0,1] (fun _ => 0)
  have h₁ := commute g g _ (h x)
  have h₂ := commute g g _ (h y)
  have hz : g.val = g.val 0 0 • (1 : M 1 R) := by
    have a := congrArg (fun m : M 1 R => m 0 1) h₁
    have b := congrArg (fun m : M 1 R => m 1 1) h₁
    have c := congrArg (fun m : M 1 R => m 0 0) h₂
    simp only [Matrix.mul_apply,sum_two] at a b c
    simp [J₂,three,x,y] at a b c
    ext i j
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> simp [b,c,← a]
  exact ⟨_,⟨scalar_sq g 0 1 rfl hz,hz⟩,fun _ hu => scalar_unique 0 (hu.2.symm.trans hz)⟩

end
end PhaseTwo.ManuscriptLate.Small
