import CharTwo.VertexPoint
import CharTwo.Finite
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Closed points of the differential cohomology ring

Over an algebraically closed field every character comes from a unique
zero of the vector field. This proof uses the squares of the linear
coordinates and does not assume the evaluation map on cohomology is
injective. The field-valued statement is converted to a statement about
all maximal ideals using the finite-type Jacobson theorem.
-/

noncomputable section
namespace CharTwo.Vertex

open MvPolynomial
set_option autoImplicit false

variable {ι K R : Type} [Field K] [CommRing R] [Algebra K R]

/-- Weak Nullstellensatz for any finite-type algebra in the local library. -/
theorem maximal_character (K : Type) [Field K] [IsAlgClosed K] [Algebra K R]
    [Algebra.FiniteType K R] (I : Ideal R) [I.IsMaximal] :
    ∃ f : R →ₐ[K] K, RingHom.ker f = I := by
  let := Ideal.Quotient.field I
  let := finite_of_finite_type_of_isJacobsonRing K (R ⧸ I)
  let := Algebra.IsIntegral.of_finite K (R ⧸ I)
  let e : K ≃ₐ[K] (R ⧸ I) :=
    AlgEquiv.ofBijective (Algebra.ofId K (R ⧸ I))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K I),?_⟩
  ext a
  rw [RingHom.mem_ker,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,
    map_eq_zero_iff e.symm e.symm.injective,Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Vanishing of functions at rational points detects the radical. -/
theorem vanishes_iff_radical (K : Type) [Field K] [IsAlgClosed K] [Algebra K R]
    [Algebra.FiniteType K R] (I : Ideal R) (a : R) :
    (∀ f : R →ₐ[K] K, I ≤ RingHom.ker f → f a = 0) ↔ a ∈ I.radical := by
  constructor
  · intro h
    let := isJacobsonRing_of_finiteType (A := K) (B := R)
    rw [Ideal.radical_eq_jacobson,Ideal.jacobson,Ideal.mem_sInf]
    rintro J ⟨hJ,hmax⟩
    obtain ⟨f,hf⟩ := maximal_character K J
    rw [← hf]
    exact h f (by rw [hf]; exact hJ)
  rintro ⟨n,hn⟩ f hf
  have he : f (a ^ n) = 0 := hf hn
  rw [map_pow] at he
  exact IsNilpotent.eq_zero ⟨n,he⟩

variable {D : Differential K (Poly ι K)} [CharP K 2]

theorem eval_squareMap_of_roots (f : D.H →ₐ[K] K) {x : ι → K}
    (hx : ∀ i, x i ^ 2 = f (squareClass D i)) (a : Poly ι K) :
    f (squareMap D a) = (aeval x a) ^ 2 := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    have he : squareMap D (C c) = algebraMap K D.H (c^2) := by
      rw [← D.cls.commutes]
      apply congrArg D.cls
      apply Subtype.ext
      change C c ^ 2 = algebraMap K (Poly ι K) (c^2)
      rw [C_eq_algebraMap,map_pow]
    rw [he,AlgHom.commutes,map_pow]
  | add a b ha hb =>
    rw [map_add,map_add,map_add,ha,hb,CharTwo.add_sq]
  | mul_X a i ha =>
    rw [map_mul,map_mul,map_mul,ha,aeval_X,mul_pow,hx i,squareMap_X]

theorem eval_cycle_of_roots (f : D.H →ₐ[K] K) {x : ι → K}
    (hx : ∀ i, x i ^ 2 = f (squareClass D i)) (z : D.cycles) :
    f (D.cls z) = aeval x z.val := by
  have he := eval_squareMap_of_roots f hx z.val
  rw [squareMap_cycle,map_pow] at he
  exact frobenius_inj K 2 he

/-- Every character of polynomial cohomology is evaluation at a zero of
the vector field. This part only requires square roots in the field. -/
theorem character_point_of_squares (hsq : ∀ a : K, ∃ b, b^2 = a) (f : D.H →ₐ[K] K) :
    ∃ (x : ι → K) (hx : ZeroOf D x), f = pointEval hx := by
  obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => hsq (f (squareClass D i))
  have hz : ZeroOf D x := by
    intro i
    let z : D.cycles := ⟨D.d (X i),D.sq _⟩
    change aeval x z.val = 0
    rw [← eval_cycle_of_roots f hx z,show D.cls z = 0 from D.exact_zero _,map_zero]
  refine ⟨x,hz,?_⟩
  apply AlgHom.ext
  intro a
  obtain ⟨z,rfl⟩ := D.cls_surjective a
  exact eval_cycle_of_roots f hx z

theorem pointEval_injective {x y : ι → K} {hx : ZeroOf D x} {hy : ZeroOf D y}
    (he : pointEval hx = pointEval hy) : x = y := by
  funext i
  apply frobenius_inj K 2
  change x i ^ 2 = y i ^ 2
  rw [← pointEval_squareClass hx,he,pointEval_squareClass hy]

variable [IsAlgClosed K]

theorem character_point (f : D.H →ₐ[K] K) :
    ∃ (x : ι → K) (hx : ZeroOf D x), f = pointEval hx :=
  character_point_of_squares (fun a => IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)) f

/-- All closed points arise from rational vectors in the nullcone. -/
theorem maximal_point [Finite ι] (I : Ideal D.H) [I.IsMaximal] :
    ∃ (x : ι → K) (hx : ZeroOf D x), pointIdeal hx = I := by
  let := D.cohomology_finiteType
  obtain ⟨f,hf⟩ := maximal_character (R := D.H) K I
  obtain ⟨x,hx,rfl⟩ := character_point f
  exact ⟨x,hx,hf⟩

/-- Rational evaluations detect exactly the nilradical of polynomial
cohomology, without a reducedness hypothesis. -/
theorem pointwise_zero_iff [Finite ι] (a : D.H) :
    (∀ x : ι → K, ∀ hx : ZeroOf D x, pointEval hx a = 0) ↔ IsNilpotent a := by
  constructor
  · intro ha
    let := D.cohomology_finiteType
    apply (vanishes_iff_radical (R := D.H) K ⊥ a).mp
    intro f _
    obtain ⟨x,hx,rfl⟩ := character_point f
    exact ha x hx
  exact fun ha _ hx => (ha.map (pointEval hx)).eq_zero

theorem eval_zero_iff_pointwise [Finite ι] (a : D.H) :
    D.eval a = 0 ↔ ∀ x : ι → K, ∀ hx : ZeroOf D x, pointEval hx a = 0 :=
  (D.eval_eq_zero_iff a).trans (pointwise_zero_iff a).symm

end CharTwo.Vertex
