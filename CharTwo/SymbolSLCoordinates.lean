import CharTwo.GroupFunctorReductive
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The functor of determinant-one two-by-two matrices

Use the actual special linear group on every commutative algebra.
The determinant relation represents this functor, so the Hopf algebra
of the example is reconstructed from the matrix multiplication law.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open Matrix.SpecialLinearGroup
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

abbrev Mat (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

theorem determinant (x : Mat R) : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 :=
  (Matrix.det_fin_two x.val).symm.trans x.prop

theorem mul_apply (x y : Mat R) (i j : Fin 2) :
    (x*y) i j = x i 0 * y 0 j + x i 1 * y 1 j :=
  Matrix.mul_apply.trans (Fin.sum_univ_two _)

def matrix (a b c e : R) (h : a*e - b*c = 1) : Mat R :=
  .mk !![a,b;c,e] (by rwa [Matrix.det_fin_two_of])

def upper (z : R) := matrix 1 z 0 1 (by simp)
def lower (z : R) := matrix 1 0 z 1 (by simp)

theorem noncommuting [Nontrivial R] :
    upper (1 : R) * lower 1 ≠ lower 1 * upper 1 := by
  intro h
  have e := congrArg (fun x : Mat R => x 0 0) h
  rw [mul_apply,mul_apply] at e
  change (1 : R)*1+1*1 = 1*1+0*0 at e
  simp at e

variable (K)

def matrices : GroupFunctor K where
  obj R _ _ := Mat R
  group _ _ _ := inferInstance
  map u := Matrix.SpecialLinearGroup.map u.toRingHom
  id _ _ _ _ := rfl
  comp _ _ _ := rfl

abbrev Index := Fin 2 × Fin 2
abbrev Poly := MvPolynomial Index K

def relation : Poly K :=
  MvPolynomial.X (0,0) * MvPolynomial.X (1,1) -
    MvPolynomial.X (0,1) * MvPolynomial.X (1,0) - 1

def ideal : Ideal (Poly K) := Ideal.span {relation K}
abbrev Coord := Poly K ⧸ ideal K
abbrev quotient : Poly K →ₐ[K] Coord K := Ideal.Quotient.mkₐ K (ideal K)

def entry (i j : Fin 2) : Coord K := quotient K (MvPolynomial.X (i,j))

abbrev a := entry K 0 0
abbrev b := entry K 0 1
abbrev c := entry K 1 0
abbrev e := entry K 1 1

theorem det_relation : a K * e K - b K * c K = 1 := by
  have h : quotient K (relation K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [relation,map_sub,map_sub,map_mul,map_mul,map_one] at h
  exact sub_eq_zero.mp h

def generic : Mat (Coord K) :=
  .mk (Matrix.of (entry K)) (by rw [Matrix.det_fin_two]; exact det_relation K)

theorem generic_entry (i j : Fin 2) : generic K i j = entry K i j := rfl

theorem finite_type : Algebra.FiniteType K (Coord K) :=
  Algebra.FiniteType.of_surjective (quotient K) (Ideal.Quotient.mkₐ_surjective _ _)

variable [Algebra K R] [Algebra K S]

def evaluate (x : Mat R) : Coord K →ₐ[K] R := by
  let f := MvPolynomial.aeval (R := K) (fun i : Index => x i.1 i.2)
  have h : ideal K ≤ RingHom.ker f.toRingHom := by
    rw [ideal,Ideal.span_singleton_le_iff_mem]
    change f (relation K) = 0
    simp only [relation,map_sub,map_mul,map_one,f,MvPolynomial.aeval_X,determinant,sub_self]
  exact Ideal.Quotient.liftₐ (ideal K) f (fun _ ha => h ha)

theorem eval_entry (x : Mat R) (i j : Fin 2) :
    evaluate K x (entry K i j) = x i j :=
  MvPolynomial.aeval_X (R := K) (fun t : Index => x t.1 t.2) (i,j)

theorem hom_ext {p q : Coord K →ₐ[K] R}
    (h : ∀ i j, p (entry K i j) = q (entry K i j)) : p = q :=
  Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext (fun t => h t.1 t.2))

def chart (R : Type) [CommRing R] [Algebra K R] : (Coord K →ₐ[K] R) ≃ Mat R where
  toFun p := Matrix.SpecialLinearGroup.map p.toRingHom (generic K)
  invFun := evaluate K
  left_inv _ := hom_ext K fun i j => eval_entry K _ i j
  right_inv x := Matrix.SpecialLinearGroup.ext _ _ (eval_entry K x)

theorem chart_entry (p : Coord K →ₐ[K] R) (i j : Fin 2) :
    chart K R p i j = p (entry K i j) := rfl

def coordinates : (matrices K).Coordinates (Coord K) where
  chart := chart K
  natural _ _ := rfl

abbrev group := (coordinates K).groupScheme

def points (R : Type) [CommRing R] [Algebra K R] : (group K).Point R ≃* Mat R :=
  (coordinates K).points R

theorem points_entry (x : (group K).Point R) (i j : Fin 2) :
    points K R x i j = x.eval (entry K i j) := rfl

theorem counit (i j : Fin 2) : (group K).ε (entry K i j) = (1 : Mat K) i j :=
  eval_entry K _ _ _

theorem inverse (i j : Fin 2) : (group K).σ (entry K i j) = (generic K)⁻¹ i j :=
  eval_entry K _ _ _

end
end CharTwo.SL2
