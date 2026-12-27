import CharTwo.GroupFunctorReductive
import CharTwo.SymbolSLCoordinates
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The general linear group GL₂ as an affine group scheme

Represent `Matrix.GeneralLinearGroup (Fin 2) R` on all commutative `K`-algebras `R`
(including nonreduced ones) by `K[a, b, c, e, t] / (t * (a * e - b * c) - 1)`.
-/
namespace CharTwo.GL2
noncomputable section
set_option autoImplicit false
open Matrix.GeneralLinearGroup
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

abbrev Mat (R : Type) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R

abbrev detInvVal (x : Mat R) : R := ((Matrix.GeneralLinearGroup.det x)⁻¹ : Rˣ)

theorem det_eq (x : Mat R) : x.val 0 0 * x.val 1 1 - x.val 0 1 * x.val 1 0 = x.val.det :=
  (Matrix.det_fin_two x.val).symm

theorem detInvVal_mul_det (x : Mat R) : detInvVal x * x.val.det = 1 :=
  (Matrix.GeneralLinearGroup.det x).inv_val

theorem det_mul_detInvVal (x : Mat R) : x.val.det * detInvVal x = 1 :=
  (Matrix.GeneralLinearGroup.det x).val_inv

theorem mul_apply (x y : Mat R) (i j : Fin 2) :
    (x * y).val i j = x.val i 0 * y.val 0 j + x.val i 1 * y.val 1 j :=
  Matrix.mul_apply.trans (Fin.sum_univ_two _)

def mkMat (a b c e t : R) (h : t * (a * e - b * c) = 1) : Mat R :=
  Matrix.nonsingInvUnit !![a, b; c, e] ⟨⟨a * e - b * c, t, by rw [mul_comm]; exact h, h⟩,
    (Matrix.det_fin_two_of a b c e).symm⟩

theorem mkMat_val (a b c e t : R) (h : t * (a * e - b * c) = 1) :
    (mkMat a b c e t h).val = !![a, b; c, e] := rfl

theorem mkMat_detInvVal (a b c e t : R) (h : t * (a * e - b * c) = 1) :
    detInvVal (mkMat a b c e t h) = t := by
  have hd : (mkMat a b c e t h).val.det = a * e - b * c := Matrix.det_fin_two_of a b c e
  have h1 : detInvVal (mkMat a b c e t h) * (a * e - b * c) = 1 := hd ▸ detInvVal_mul_det _
  calc
    detInvVal (mkMat a b c e t h) = detInvVal (mkMat a b c e t h) * 1 := (mul_one _).symm
    _ = detInvVal (mkMat a b c e t h) * ((a * e - b * c) * t) := by rw [mul_comm _ t, h]
    _ = (detInvVal (mkMat a b c e t h) * (a * e - b * c)) * t := (mul_assoc _ _ _).symm
    _ = t := by rw [h1, one_mul]

theorem inv_entry_char2 [CharP R 2] (x : Mat R) :
    x⁻¹.val 0 0 = detInvVal x * x.val 1 1 ∧
    x⁻¹.val 0 1 = detInvVal x * x.val 0 1 ∧
    x⁻¹.val 1 0 = detInvVal x * x.val 1 0 ∧
    x⁻¹.val 1 1 = detInvVal x * x.val 0 0 := by
  have hi : x⁻¹.val = detInvVal x • Matrix.adjugate x.val := by
    have hmul : x.val * (detInvVal x • Matrix.adjugate x.val) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, detInvVal_mul_det, one_smul]
    calc
      x⁻¹.val = x⁻¹.val * 1 := (Matrix.mul_one _).symm
      _ = x⁻¹.val * (x.val * (detInvVal x • Matrix.adjugate x.val)) := by rw [hmul]
      _ = (x⁻¹.val * x.val) * (detInvVal x • Matrix.adjugate x.val) := (Matrix.mul_assoc _ _ _).symm
      _ = detInvVal x • Matrix.adjugate x.val := by
        rw [show x⁻¹.val * x.val = (x⁻¹ * x).val from rfl, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [hi]
  have hadj : Matrix.adjugate x.val = !![x.val 1 1, -x.val 0 1; -x.val 1 0, x.val 0 0] := by
    rw [Matrix.adjugate_fin_two]
  rw [hadj]
  simp [Matrix.smul_apply, smul_eq_mul, CharTwo.neg_eq]

variable (K)

def functor : GroupFunctor K where
  obj R _ _ := Mat R
  group _ _ _ := inferInstance
  map u := Matrix.GeneralLinearGroup.map u.toRingHom
  id _ _ _ _ := Units.ext (Matrix.ext fun _ _ => rfl)
  comp _ _ _ := Units.ext (Matrix.ext fun _ _ => rfl)

abbrev Index := Fin 2 × Fin 2 ⊕ Unit
abbrev Poly := MvPolynomial Index K

def detPoly : Poly K :=
  MvPolynomial.X (Sum.inl (0, 0)) * MvPolynomial.X (Sum.inl (1, 1)) -
    MvPolynomial.X (Sum.inl (0, 1)) * MvPolynomial.X (Sum.inl (1, 0))

def relation : Poly K := MvPolynomial.X (Sum.inr ()) * detPoly K - 1

def ideal : Ideal (Poly K) := Ideal.span {relation K}
abbrev Coord := Poly K ⧸ ideal K
abbrev quotient : Poly K →ₐ[K] Coord K := Ideal.Quotient.mkₐ K (ideal K)

def entry (i j : Fin 2) : Coord K := quotient K (MvPolynomial.X (Sum.inl (i, j)))
def detInv : Coord K := quotient K (MvPolynomial.X (Sum.inr ()))

abbrev a := entry K 0 0
abbrev b := entry K 0 1
abbrev c := entry K 1 0
abbrev e := entry K 1 1

def det : Coord K := a K * e K - b K * c K

theorem detInv_mul_det_coord : detInv K * det K = 1 := by
  have h : quotient K (relation K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [relation, detPoly, map_sub, map_mul, map_sub, map_mul, map_mul, map_one] at h
  exact sub_eq_zero.mp h

theorem det_mul_detInv_coord : det K * detInv K = 1 :=
  (mul_comm _ _).trans (detInv_mul_det_coord K)

def generic : Mat (Coord K) :=
  mkMat (a K) (b K) (c K) (e K) (detInv K) (detInv_mul_det_coord K)

theorem generic_entry (i j : Fin 2) : (generic K).val i j = entry K i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem generic_detInvVal : detInvVal (generic K) = detInv K :=
  mkMat_detInvVal _ _ _ _ _ _

theorem finite_type : Algebra.FiniteType K (Coord K) :=
  Algebra.FiniteType.of_surjective (quotient K) (Ideal.Quotient.mkₐ_surjective _ _)

variable [Algebra K R] [Algebra K S]

def evaluate (x : Mat R) : Coord K →ₐ[K] R := by
  let f := MvPolynomial.aeval (R := K) (Sum.elim (fun t : Fin 2 × Fin 2 => x.val t.1 t.2)
    (fun _ : Unit => detInvVal x))
  have h : ideal K ≤ RingHom.ker f.toRingHom := by
    rw [ideal, Ideal.span_singleton_le_iff_mem]
    change f (relation K) = 0
    simp only [relation, detPoly, map_sub, map_mul, map_one, f, MvPolynomial.aeval_X,
      Sum.elim_inl, Sum.elim_inr, det_eq, detInvVal_mul_det, sub_self]
  exact Ideal.Quotient.liftₐ (ideal K) f (fun _ ha => h ha)

theorem eval_entry (x : Mat R) (i j : Fin 2) :
    evaluate K x (entry K i j) = x.val i j :=
  MvPolynomial.aeval_X (R := K) _ (Sum.inl (i, j))

theorem eval_detInv (x : Mat R) : evaluate K x (detInv K) = detInvVal x :=
  MvPolynomial.aeval_X (R := K) _ (Sum.inr ())

theorem eval_det (x : Mat R) : evaluate K x (det K) = x.val.det := by
  rw [det, map_sub, map_mul, map_mul, eval_entry, eval_entry, eval_entry, eval_entry, det_eq]

theorem hom_ext {p q : Coord K →ₐ[K] R}
    (he : ∀ i j, p (entry K i j) = q (entry K i j))
    (ht : p (detInv K) = q (detInv K)) : p = q := by
  apply Ideal.Quotient.algHom_ext K
  apply MvPolynomial.algHom_ext
  rintro (⟨i, j⟩ | ⟨⟩)
  · exact he i j
  · exact ht

def chart (R : Type) [CommRing R] [Algebra K R] : (Coord K →ₐ[K] R) ≃ Mat R where
  toFun p := Matrix.GeneralLinearGroup.map p.toRingHom (generic K)
  invFun := evaluate K
  left_inv p := by
    apply hom_ext K
    · intro i j
      rw [eval_entry]
      change p ((generic K).val i j) = p (entry K i j)
      rw [generic_entry]
    · rw [eval_detInv]
      have hd : (Matrix.GeneralLinearGroup.map p.toRingHom (generic K)).val.det = p (det K) := by
        change ((generic K).val.map p.toRingHom).det = p (det K)
        rw [Matrix.det_fin_two, det, map_sub, map_mul, map_mul]
        simp only [Matrix.map_apply, generic_entry]
        rfl
      have h1 : detInvVal (Matrix.GeneralLinearGroup.map p.toRingHom (generic K)) * p (det K) = 1 :=
        hd ▸ detInvVal_mul_det _
      have h2 : p (det K) * p (detInv K) = 1 := by rw [← map_mul, det_mul_detInv_coord, map_one]
      calc
        detInvVal (Matrix.GeneralLinearGroup.map p.toRingHom (generic K))
            = detInvVal _ * (p (det K) * p (detInv K)) := by rw [h2, mul_one]
        _ = (detInvVal _ * p (det K)) * p (detInv K) := (mul_assoc _ _ _).symm
        _ = p (detInv K) := by rw [h1, one_mul]
  right_inv x := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change evaluate K x ((generic K).val i j) = x.val i j
    rw [generic_entry, eval_entry]

theorem chart_entry (p : Coord K →ₐ[K] R) (i j : Fin 2) :
    (chart K R p).val i j = p (entry K i j) := by
  change p ((generic K).val i j) = p (entry K i j)
  rw [generic_entry]

def coordinates : (functor K).Coordinates (Coord K) where
  chart := chart K
  natural _ _ := Units.ext (Matrix.ext fun _ _ => rfl)

abbrev group := (coordinates K).groupScheme

def points (R : Type) [CommRing R] [Algebra K R] : (group K).Point R ≃* Mat R :=
  (coordinates K).points R

theorem points_entry (x : (group K).Point R) (i j : Fin 2) :
    (points K R x).val i j = x.eval (entry K i j) := chart_entry K x.eval i j

theorem points_detInv (x : (group K).Point R) :
    detInvVal (points K R x) = x.eval (detInv K) := by
  have he : evaluate K (points K R x) = x.eval := (chart K R).left_inv x.eval
  rw [← eval_detInv K (points K R x), he]

theorem counit_entry (i j : Fin 2) : (group K).ε (entry K i j) = (1 : Matrix (Fin 2) (Fin 2) K) i j :=
  eval_entry K (1 : Mat K) i j

theorem counit_detInv : (group K).ε (detInv K) = 1 := by
  rw [show (group K).ε = evaluate K (1 : Mat K) from rfl, eval_detInv, detInvVal, map_one, inv_one,
    Units.val_one]

theorem counit_det : (group K).ε (det K) = 1 := by
  rw [det, map_sub, map_mul, map_mul, counit_entry, counit_entry, counit_entry, counit_entry]
  simp

theorem inverse_entry (i j : Fin 2) : (group K).σ (entry K i j) = (generic K)⁻¹.val i j :=
  eval_entry K (generic K)⁻¹ i j

theorem inverse_detInv : (group K).σ (detInv K) = det K := by
  change evaluate K (generic K)⁻¹ (detInv K) = det K
  rw [eval_detInv, detInvVal, map_inv, inv_inv]
  exact Matrix.det_fin_two_of _ _ _ _

theorem coord_nontrivial : Nontrivial (Coord K) :=
  RingHom.domain_nontrivial (group K).ε.toRingHom

theorem coord_char [CharP K 2] : CharP (Coord K) 2 :=
  letI := coord_nontrivial K
  charP_of_injective_algebraMap (algebraMap K (Coord K)).injective 2

theorem σ_entries [CharP K 2] :
    (group K).σ (a K) = detInv K * e K ∧
    (group K).σ (b K) = detInv K * b K ∧
    (group K).σ (c K) = detInv K * c K ∧
    (group K).σ (e K) = detInv K * a K := by
  let := coord_char K
  have h := inv_entry_char2 (generic K)
  rw [generic_detInvVal] at h
  simp only [generic_entry] at h
  exact ⟨(inverse_entry K 0 0).trans h.1, (inverse_entry K 0 1).trans h.2.1,
    (inverse_entry K 1 0).trans h.2.2.1, (inverse_entry K 1 1).trans h.2.2.2⟩

theorem σ_det [CharP K 2] : (group K).σ (det K) = detInv K := by
  have h := congrArg (group K).σ (inverse_detInv K)
  rw [(group K).involutive] at h
  exact h.symm

end
end CharTwo.GL2
