import CharTwo.SymbolPGLMatrix

/-! # The natural homomorphism GL₂ → PGL₂, and its kernel -/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup Algebra.TensorProduct Matrix.GeneralLinearGroup
variable {R W : Type} [CommRing R] [CommRing W]

theorem M_mul (g h : GL2 R) (i : I) :
    M (g*h) i = M g (left i 0) * M h (right i 0) + M g (left i 1) * M h (right i 1) :=
  Matrix.mul_apply.trans (Fin.sum_univ_two _)

theorem detInv_mul (g h : GL2 R) : detInv (g*h) = detInv g * detInv h := by
  rw [detInv,map_mul,mul_inv,Units.val_mul]

theorem ratio_mul (g h : GL2 R) (i j : I) :
    ratio (g*h) i j =
      (ratio g (left i 0) (left j 0) * ratio h (right i 0) (right j 0) +
       ratio g (left i 0) (left j 1) * ratio h (right i 0) (right j 1)) +
      (ratio g (left i 1) (left j 0) * ratio h (right i 1) (right j 0) +
       ratio g (left i 1) (left j 1) * ratio h (right i 1) (right j 1)) := by
  simp only [ratio,detInv_mul,M_mul]
  ring

variable (K : Type) [Field K] [CharP K 2] [Algebra K R] [Algebra K W]

theorem projective_mul (g h : GL2 R) :
    projectivePoint K (g*h) = projectivePoint K g * projectivePoint K h := by
  apply Point.ext
  apply hom_ext
  intro i j
  rw [projective_q,ratio_mul,Point.mul_eval,delta_q]
  simp only [four,term,map_add,productMap_apply_tmul,projective_q]

def fromGL (R : Type) [CommRing R] [Algebra K R] : GL2 R →* (group K).Point R :=
  MonoidHom.mk' (projectivePoint K) (projective_mul K)

theorem fromGL_q (g : GL2 R) (i j : I) :
    (fromGL K R g).eval (q K i j) = ratio g i j := projective_q K g i j

theorem fromGL_SL (z : (S K).Point R) :
    fromGL K R (Matrix.SpecialLinearGroup.toGL (SL2.points K R z)) = (projection K).point z :=
  projective_SL K z

theorem fromGL_natural (f : R →ₐ[K] W) (g : GL2 R) :
    Point.extend f (fromGL K R g) =
      fromGL K W (Matrix.GeneralLinearGroup.map f.toRingHom g) := by
  have hd : f (detInv g) = detInv (Matrix.GeneralLinearGroup.map f.toRingHom g) := by
    change f.toRingHom (g⁻¹.val.det) = (g⁻¹.val.map f.toRingHom).det
    exact RingHom.map_det _ _
  apply Point.ext
  apply hom_ext
  intro i j
  rw [Point.extend_eval,fromGL_q,fromGL_q,ratio,ratio,map_mul,map_mul,hd]
  rfl

theorem fromGL_scalar (t : Rˣ) : fromGL K R (scalar (Fin 2) t) = 1 := by
  have he (i : I) : M (scalar (Fin 2) t) i = t.val * M (1 : GL2 R) i := by
    change Matrix.scalar (Fin 2) t.val i.1 i.2 = _ * (1 : Matrix (Fin 2) (Fin 2) R) i.1 i.2
    rw [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
    split <;> simp
  rw [←map_one (fromGL K R)]
  apply Point.ext
  apply hom_ext
  intro i j
  rw [fromGL_q,fromGL_q,ratio,ratio,he,he,mul_mul_mul_comm t.val,←mul_assoc,detInv,det_scalar,
    Fintype.card_fin,←pow_two,←Units.val_pow_eq_pow_val,←Units.val_mul,inv_mul_cancel,Units.val_one,detInv,map_one,inv_one,Units.val_one]

theorem fromGL_kernel (g : GL2 R) :
    fromGL K R g = 1 ↔ ∃ t : Rˣ, g = scalar (Fin 2) t := by
  constructor
  · intro h
    have he (i : I) : (detInv g * M g ia) * M g i = M (1 : GL2 R) i := by
      rw [mul_assoc]
      change ratio g ia i = _
      rw [←fromGL_q K,h,←map_one (fromGL K R),fromGL_q,ratio,detInv,map_one,inv_one,
        Units.val_one,one_mul]
      exact one_mul _
    have ha : (detInv g * M g ia) * M g ia = 1 := he ia
    let t := Units.mkOfMulEqOne (M g ia) (detInv g * M g ia) ((mul_comm _ _).trans ha)
    refine ⟨t,Units.ext (Matrix.ext fun i j => ?_)⟩
    change M g (i,j) = Matrix.scalar (Fin 2) t.val i j
    have e := congrArg (M g ia * ·) (he (i,j))
    rw [←mul_assoc,mul_comm (M g ia) (detInv g * M g ia),ha,one_mul] at e
    rw [e]
    change t.val * (1 : Matrix (Fin 2) (Fin 2) R) i j = _
    rw [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
    split <;> simp
  rintro ⟨t,rfl⟩
  exact fromGL_scalar K t

theorem matrix_lift (z : (group K).Point R) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (_ : Algebra R T)
      (_ : IsScalarTower K R T) (_ : Algebra.FinitePresentation R T),
      FaithfulTensor R T ∧ ∃ y : GL2 T,
        fromGL K T y = Point.extend (IsScalarTower.toAlgHom K R T) z := by
  obtain ⟨T,c,b,a,t,f,h,y,hy⟩ := local_lift K z
  exact ⟨T,c,b,a,t,f,h,_,(fromGL_SL K y).trans hy⟩

end
end CharTwo.PGL2
