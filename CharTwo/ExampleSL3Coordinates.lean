import CharTwo.GroupFunctorReductive
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The functor of determinant-one three-by-three matrices

Use the actual special linear group `SL₃(R)` on every commutative algebra `R`.
The determinant-one quotient of the nine-variable polynomial ring represents
this functor, so the Hopf algebra of `SL₃` is reconstructed from the matrix
multiplication law.
-/
namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false
open Matrix.SpecialLinearGroup
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

abbrev Mat (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin 3) R

theorem determinant (x : Mat R) : x.val.det = 1 := x.prop

theorem mul_apply (x y : Mat R) (i j : Fin 3) :
    (x * y) i j = x i 0 * y 0 j + x i 1 * y 1 j + x i 2 * y 2 j :=
  Matrix.mul_apply.trans (Fin.sum_univ_three _)

def transvec {i j : Fin 3} (h : i ≠ j) (z : R) : Mat R :=
  Matrix.SpecialLinearGroup.transvection h z

theorem transvec_apply {i j : Fin 3} (h : i ≠ j) (z : R) (u v : Fin 3) :
    transvec h z u v = (if u = v then 1 else 0) + (if i = u ∧ j = v then z else 0) := by
  change ((1 : Matrix (Fin 3) (Fin 3) R) + Matrix.single i j z) u v = _
  simp [Matrix.one_apply, Matrix.single_apply]

theorem noncommuting [Nontrivial R] :
    transvec (show (0 : Fin 3) ≠ 1 by decide) (1 : R) *
      transvec (show (1 : Fin 3) ≠ 0 by decide) 1 ≠
    transvec (show (1 : Fin 3) ≠ 0 by decide) (1 : R) *
      transvec (show (0 : Fin 3) ≠ 1 by decide) 1 := by
  intro h
  have e := congrArg (fun x : Mat R => x 0 0) h
  rw [mul_apply, mul_apply] at e
  simp only [transvec_apply] at e
  simp at e

variable (K)

def matrices : GroupFunctor K where
  obj R _ _ := Mat R
  group _ _ _ := inferInstance
  map u := Matrix.SpecialLinearGroup.map u.toRingHom
  id _ _ _ _ := rfl
  comp _ _ _ := rfl

abbrev Index := Fin 3 × Fin 3
abbrev Poly := MvPolynomial Index K

def genericPolyMatrix : Matrix (Fin 3) (Fin 3) (Poly K) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

def relation : Poly K := (genericPolyMatrix K).det - 1

def ideal : Ideal (Poly K) := Ideal.span {relation K}
abbrev Coord := Poly K ⧸ ideal K
abbrev quotient : Poly K →ₐ[K] Coord K := Ideal.Quotient.mkₐ K (ideal K)

def entry (i j : Fin 3) : Coord K := quotient K (MvPolynomial.X (i, j))

theorem det_relation : (Matrix.of (entry K)).det = 1 := by
  have h : quotient K (relation K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [relation, map_sub, map_one, sub_eq_zero] at h
  have hm : (quotient K).toRingHom.mapMatrix (genericPolyMatrix K) = Matrix.of (entry K) := by
    ext i j
    rfl
  rw [← hm, ← RingHom.map_det (quotient K).toRingHom]
  exact h

def generic : Mat (Coord K) := .mk (Matrix.of (entry K)) (det_relation K)

theorem generic_entry (i j : Fin 3) : generic K i j = entry K i j := rfl

theorem finite_type : Algebra.FiniteType K (Coord K) :=
  Algebra.FiniteType.of_surjective (quotient K) (Ideal.Quotient.mkₐ_surjective _ _)

variable [Algebra K R] [Algebra K S]

def evaluate (x : Mat R) : Coord K →ₐ[K] R := by
  let f := MvPolynomial.aeval (R := K) (fun i : Index => x i.1 i.2)
  have h : ideal K ≤ RingHom.ker f.toRingHom := by
    rw [ideal, Ideal.span_singleton_le_iff_mem]
    change f (relation K) = 0
    have hm : f.toRingHom.mapMatrix (genericPolyMatrix K) = x.val := by
      ext i j
      exact MvPolynomial.aeval_X (R := K) (fun t : Index => x t.1 t.2) (i, j)
    rw [relation, map_sub, map_one, sub_eq_zero]
    exact (RingHom.map_det f.toRingHom (genericPolyMatrix K)).trans (by rw [hm, determinant])
  exact Ideal.Quotient.liftₐ (ideal K) f (fun _ ha => h ha)

theorem eval_entry (x : Mat R) (i j : Fin 3) :
    evaluate K x (entry K i j) = x i j :=
  MvPolynomial.aeval_X (R := K) (fun t : Index => x t.1 t.2) (i, j)

theorem hom_ext {p q : Coord K →ₐ[K] R}
    (h : ∀ i j, p (entry K i j) = q (entry K i j)) : p = q :=
  Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext (fun t => h t.1 t.2))

def chart (R : Type) [CommRing R] [Algebra K R] : (Coord K →ₐ[K] R) ≃ Mat R where
  toFun p := Matrix.SpecialLinearGroup.map p.toRingHom (generic K)
  invFun := evaluate K
  left_inv _ := hom_ext K fun i j => eval_entry K _ i j
  right_inv x := Matrix.SpecialLinearGroup.ext _ _ (eval_entry K x)

theorem chart_entry (p : Coord K →ₐ[K] R) (i j : Fin 3) :
    chart K R p i j = p (entry K i j) := rfl

def coordinates : (matrices K).Coordinates (Coord K) where
  chart := chart K
  natural _ _ := rfl

abbrev group := (coordinates K).groupScheme

def points (R : Type) [CommRing R] [Algebra K R] : (group K).Point R ≃* Mat R :=
  (coordinates K).points R

theorem points_entry (x : (group K).Point R) (i j : Fin 3) :
    points K R x i j = x.eval (entry K i j) := rfl

theorem points_symm_eval (x : Mat R) (i j : Fin 3) :
    ((points K R).symm x).eval (entry K i j) = x i j :=
  eval_entry K x i j

theorem counit (i j : Fin 3) : (group K).ε (entry K i j) = (1 : Mat K) i j :=
  eval_entry K _ _ _

theorem inverse (i j : Fin 3) : (group K).σ (entry K i j) = (generic K)⁻¹ i j :=
  eval_entry K _ _ _

theorem coord_char [CharP K 2] : CharP (Coord K) 2 := by
  let := (group K).nontrivial_ring
  exact CharP.of_ringHom_of_ne_zero (algebraMap K (Coord K)) 2 (by decide)

end
end CharTwo.SL3
