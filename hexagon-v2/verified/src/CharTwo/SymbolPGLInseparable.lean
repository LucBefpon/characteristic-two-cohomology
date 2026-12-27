import CharTwo.SymbolPGLProjectiveMatrices

/-!
# Detecting the inseparable central cover

A projective matrix has a global determinant-one representative if and
only if its determinant is a square in the units. On the dual numbers
the cover misses a point and its kernel is nontrivial.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.DualTest Symbol.Jets
variable (K : Type) [Field K] [CharP K 2]
variable {R : Type} [CommRing R] [Algebra K R]

theorem SL_lift_iff (g : GL2 R) :
    (∃ z : (S K).Point R, (projection K).point z = fromGL K R g) ↔
      ∃ t : Rˣ, t^2 = Matrix.GeneralLinearGroup.det g := by
  constructor
  · rintro ⟨z,hz⟩
    rw [←fromGL_SL] at hz
    obtain ⟨t,ht⟩ := (same_matrix K _ _).mp hz.symm
    refine ⟨t,?_⟩
    rw [ht,map_mul,Matrix.GeneralLinearGroup.det_scalar,Fintype.card_fin,
      Matrix.SpecialLinearGroup.coeToGL_det,mul_one]
  rintro ⟨t,ht⟩
  let y := Matrix.GeneralLinearGroup.scalar (Fin 2) t⁻¹ * g
  have hy : y ∈ (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := R)).range := by
    rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det,MonoidHom.mem_ker]
    dsimp only [y]
    rw [map_mul,Matrix.GeneralLinearGroup.det_scalar,Fintype.card_fin,←ht,inv_pow,
      inv_mul_cancel]
  obtain ⟨m,hm⟩ := hy
  refine ⟨(SL2.points K R).symm m,?_⟩
  rw [←fromGL_SL,MulEquiv.apply_symm_apply,hm]
  exact (same_matrix K _ _).mpr ⟨_,rfl⟩

abbrev infinitesimal : Trunc K 2 := 1 + epsilon K

theorem infinitesimal_sq : infinitesimal K * infinitesimal K = 1 := by
  rw [←pow_two,infinitesimal,AffineGroup.add_sq K,one_pow,pow_two (epsilon K),epsilon_square,
    add_zero]

omit [CharP K 2] in
theorem infinitesimal_slope : DualTest.slope K K (infinitesimal K) = 1 := by
  rw [infinitesimal,map_add]
  have ho : DualTest.slope K K 1 = 0 := by
    rw [←map_one (cut K (B := K) 2),slope_cut,Polynomial.coeff_one,ite_eq_right one_ne_zero]
  rw [ho,zero_add]
  change DualTest.slope K K (cut K 2 Polynomial.X) = 1
  rw [slope_cut,Polynomial.coeff_X_one]

theorem infinitesimal_nonsquare : ¬∃ y : Trunc K 2, y^2 = infinitesimal K := by
  rintro ⟨y,hy⟩
  have he := infinitesimal_slope K
  rw [←hy,pow_two y,DualTest.slope_mul,twice K] at he
  exact zero_ne_one he

theorem infinitesimal_ne : infinitesimal K ≠ 1 := fun he =>
  infinitesimal_nonsquare K ⟨1,(one_pow _).trans he.symm⟩

def infinitesimalPoint : (S K).Point (Trunc K 2) :=
  ⟨SL2.evaluate K (SL2.matrix (infinitesimal K) 0 0 (infinitesimal K)
    (by rw [infinitesimal_sq,zero_mul,sub_zero]))⟩

theorem kernel_nontrivial :
    infinitesimalPoint K ≠ 1 ∧ (projection K).point (infinitesimalPoint K) = 1 := by
  let t := infinitesimal K
  have hm : SL2.points K _ (infinitesimalPoint K) =
      SL2.matrix t 0 0 t (by rw [show t*t = 1 from infinitesimal_sq K,zero_mul,sub_zero]) :=
    (SL2.chart K _).apply_symm_apply _
  constructor
  · intro h
    rw [h,map_one] at hm
    exact infinitesimal_ne K (congrArg (fun z : SL2.Mat (Trunc K 2) => z 0 0) hm.symm)
  rw [←fromGL_SL,hm,fromGL_kernel]
  let s := Units.mkOfMulEqOne t t (infinitesimal_sq K)
  refine ⟨s,Units.ext (Matrix.ext fun i j => ?_)⟩
  change _ = Matrix.scalar (Fin 2) t i j
  rw [Matrix.scalar_apply,Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> rfl

theorem nonlifting :
    ∃ y : (group K).Point (Trunc K 2), ¬∃ z : (S K).Point (Trunc K 2), (projection K).point z = y := by
  let t := Units.mkOfMulEqOne _ _ (infinitesimal_sq K)
  obtain ⟨g,hg⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 2) t
  refine ⟨fromGL K _ g,fun h => ?_⟩
  obtain ⟨r,hr⟩ := (SL_lift_iff K g).mp h
  exact infinitesimal_nonsquare K ⟨r.val,(Units.val_pow_eq_pow_val _ _).symm.trans
    (congrArg Units.val (hr.trans hg))⟩

end
end CharTwo.PGL2
