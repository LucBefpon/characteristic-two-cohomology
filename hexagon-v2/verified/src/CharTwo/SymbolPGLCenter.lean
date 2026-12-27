import CharTwo.SymbolPGLInseparable

/-! # Detection of the whole center on every test algebra -/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup
variable {R : Type} [CommRing R]

theorem commute_scalar (m n : SL2.Mat R) (t : R)
    (h : ∀ i j : Fin 2, m i j = t * (1 : SL2.Mat R) i j) : n*m = m*n := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [SL2.mul_apply,SL2.mul_apply,h,h,h,h]
  change n i 0 * (t * (1 : Matrix (Fin 2) (Fin 2) R) 0 j) +
    n i 1 * (t * (1 : Matrix (Fin 2) (Fin 2) R) 1 j) =
    t * (1 : Matrix (Fin 2) (Fin 2) R) i 0 * n 0 j +
    t * (1 : Matrix (Fin 2) (Fin 2) R) i 1 * n 1 j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,mul_comm]

theorem center_scalar (m : SL2.Mat R) (h : ∀ n : SL2.Mat R, n*m = m*n) :
    ∃ t : Rˣ, Matrix.SpecialLinearGroup.toGL m = Matrix.GeneralLinearGroup.scalar (Fin 2) t := by
  have he := congrArg (fun z : SL2.Mat R => z 0 1) (h (SL2.upper 1))
  have hc := congrArg (fun z : SL2.Mat R => z 0 0) (h (SL2.upper 1))
  have hb := congrArg (fun z : SL2.Mat R => z 0 0) (h (SL2.lower 1))
  simp only [SL2.mul_apply] at he hc hb
  change 1*m 0 1 + 1*m 1 1 = m 0 0 * 1 + m 0 1 * 1 at he
  change 1*m 0 0 + 1*m 1 0 = m 0 0 * 1 + m 0 1 * 0 at hc
  change 1*m 0 0 + 0*m 1 0 = m 0 0 * 1 + m 0 1 * 1 at hb
  simp only [one_mul,mul_one,mul_zero,zero_mul,add_zero,add_eq_left] at he hc hb
  have h1 : m 1 1 = m 0 0 := by rw [add_comm] at he;exact add_right_cancel he
  have hd := SL2.determinant m
  rw [h1,hc,mul_zero,sub_zero] at hd
  let t := Units.mkOfMulEqOne _ _ hd
  refine ⟨t,Units.ext (Matrix.ext fun i j => ?_)⟩
  change m i j = Matrix.scalar (Fin 2) (m 0 0) i j
  rw [Matrix.scalar_apply,Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j
  · rfl
  · exact add_left_cancel (hb.symm.trans (add_zero _).symm)
  · exact hc
  · exact h1

variable (K : Type) [Field K] [CharP K 2] [Algebra K R]

theorem kernel_center : ((projection K).point (R := R)).ker = Subgroup.center ((S K).Point R) := by
  ext z
  rw [MonoidHom.mem_ker,Subgroup.mem_center_iff]
  constructor
  · intro h y
    obtain ⟨t,⟨_,ht⟩,_⟩ := (kernel K z).mp h
    apply (SL2.points K R).injective
    rw [map_mul,map_mul]
    exact commute_scalar _ _ t ht
  intro h
  rw [←fromGL_SL,fromGL_kernel]
  apply center_scalar
  intro n
  obtain ⟨y,rfl⟩ := (SL2.points K R).surjective n
  rw [←map_mul,h, map_mul]

end
end CharTwo.PGL2
