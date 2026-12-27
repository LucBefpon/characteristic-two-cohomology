import CharTwo.GroupFunctorReductive
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # Special linear groups in Examples 11.3 and 11.4 -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open Matrix.SpecialLinearGroup

abbrev I (n : ℕ) := Fin (n+1)
abbrev MatrixN (n : ℕ) (R : Type) := Matrix (I n) (I n) R
abbrev Mat (n : ℕ) (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (I n) R

theorem determinant (x : Mat n R) : x.val.det = 1 := x.prop

theorem mul_apply (x y : Mat n R) (i j : I n) :
    (x*y) i j = ∑ k, x i k * y k j := Matrix.mul_apply

def transvec {i j : I n} (h : i ≠ j) (z : R) : Mat n R :=
  Matrix.SpecialLinearGroup.transvection h z

theorem transvec_apply {i j : I n} (h : i ≠ j) (z : R) (u v : I n) :
    transvec h z u v = (if u = v then 1 else 0) + (if i = u ∧ j = v then z else 0) := by
  change ((1 : Matrix (I n) (I n) R) + Matrix.single i j z) u v = _
  simp [Matrix.one_apply, Matrix.single_apply]

variable (K) (n : ℕ)

def matrices : GroupFunctor K where
  obj R _ _ := Mat n R
  group _ _ _ := inferInstance
  map u := Matrix.SpecialLinearGroup.map u.toRingHom
  id _ _ _ _ := rfl
  comp _ _ _ := rfl

abbrev Index := I n × I n
abbrev Poly := MvPolynomial (Index n) K

def genericPolyMatrix : Matrix (I n) (I n) (Poly K n) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

def relation : Poly K n := (genericPolyMatrix K n).det - 1

def ideal : Ideal (Poly K n) := Ideal.span {relation K n}
abbrev Coord := Poly K n ⧸ ideal K n
abbrev quotient : Poly K n →ₐ[K] Coord K n := Ideal.Quotient.mkₐ K (ideal K n)

def entry (i j : I n) : Coord K n := quotient K n (MvPolynomial.X (i, j))

theorem det_relation : (Matrix.of (entry K n)).det = 1 := by
  have h : quotient K n (relation K n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [relation, map_sub, map_one, sub_eq_zero] at h
  have hm : (quotient K n).toRingHom.mapMatrix (genericPolyMatrix K n) = Matrix.of (entry K n) := by
    ext i j
    rfl
  rw [← hm, ← RingHom.map_det (quotient K n).toRingHom]
  exact h

def generic : Mat n (Coord K n) := .mk (Matrix.of (entry K n)) (det_relation K n)

theorem generic_entry (i j : I n) : generic K n i j = entry K n i j := rfl

theorem finite_type : Algebra.FiniteType K (Coord K n) :=
  Algebra.FiniteType.of_surjective (quotient K n) (Ideal.Quotient.mkₐ_surjective _ _)

variable [Algebra K R] [Algebra K S]

def evaluate (x : Mat n R) : Coord K n →ₐ[K] R := by
  let f := MvPolynomial.aeval (R := K) (fun i : (Index n) => x i.1 i.2)
  have h : ideal K n ≤ RingHom.ker f.toRingHom := by
    rw [ideal, Ideal.span_singleton_le_iff_mem]
    change f (relation K n) = 0
    have hm : f.toRingHom.mapMatrix (genericPolyMatrix K n) = x.val := by
      ext i j
      exact MvPolynomial.aeval_X (R := K) (fun t : (Index n) => x t.1 t.2) (i, j)
    rw [relation, map_sub, map_one, sub_eq_zero]
    exact (RingHom.map_det f.toRingHom (genericPolyMatrix K n)).trans (by rw [hm, determinant])
  exact Ideal.Quotient.liftₐ (ideal K n) f (fun _ ha => h ha)

theorem eval_entry (x : Mat n R) (i j : I n) :
    evaluate K n x (entry K n i j) = x i j :=
  MvPolynomial.aeval_X (R := K) (fun t : (Index n) => x t.1 t.2) (i, j)

theorem hom_ext {p q : Coord K n →ₐ[K] R}
    (h : ∀ i j, p (entry K n i j) = q (entry K n i j)) : p = q :=
  Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext (fun t => h t.1 t.2))

def chart (R : Type) [CommRing R] [Algebra K R] : (Coord K n →ₐ[K] R) ≃ Mat n R where
  toFun p := Matrix.SpecialLinearGroup.map p.toRingHom (generic K n)
  invFun := evaluate K n
  left_inv _ := hom_ext K n fun i j => eval_entry K n _ i j
  right_inv x := Matrix.SpecialLinearGroup.ext _ _ (eval_entry K n x)

theorem chart_entry (p : Coord K n →ₐ[K] R) (i j : I n) :
    chart K n R p i j = p (entry K n i j) := rfl

def coordinates : (matrices K n).Coordinates (Coord K n) where
  chart := chart K n
  natural _ _ := rfl

abbrev group := (coordinates K n).groupScheme

def points (R : Type) [CommRing R] [Algebra K R] : (group K n).Point R ≃* Mat n R :=
  (coordinates K n).points R

theorem points_entry (x : (group K n).Point R) (i j : I n) :
    points K n R x i j = x.eval (entry K n i j) := rfl

theorem points_symm_eval (x : Mat n R) (i j : I n) :
    ((points K n R).symm x).eval (entry K n i j) = x i j :=
  eval_entry K n x i j

theorem counit (i j : I n) : (group K n).ε (entry K n i j) = (1 : Mat n K) i j :=
  eval_entry K n _ _ _

theorem inverse (i j : I n) : (group K n).σ (entry K n i j) = (generic K n)⁻¹ i j :=
  eval_entry K n _ _ _

theorem coord_char [CharP K 2] : CharP (Coord K n) 2 := by
  let := (group K n).nontrivial_ring
  exact CharP.of_ringHom_of_ne_zero (algebraMap K (Coord K n)) 2 (by decide)

end
end PhaseTwo.Manuscript.Special
