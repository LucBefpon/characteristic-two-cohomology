import CharTwo.TensorCoefficients

/-!
# The image of relative Frobenius as an equalizer

On a smooth finite type affine scheme the functions that cannot distinguish
two maps agreeing on squares are exactly the subalgebra generated over the
base field by squares. We explicitly split the inclusion as a map of
modules over this subalgebra and test at the relative tensor square.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open MvPolynomial Cartier
variable {K A B ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B]

/-- Image of relative Frobenius on coordinate rings. -/
def squares (K A : Type) [Field K] [CommRing A] [Algebra K A] : Subalgebra K A :=
  Algebra.adjoin K (Set.range fun a : A => a ^ 2)

theorem sq_mem (K : Type) [Field K] [Algebra K A] (a : A) : a ^ 2 ∈ squares K A :=
  Algebra.subset_adjoin ⟨a, rfl⟩

theorem map_mem_squares (f : A →ₐ[K] B) {a : A} (ha : a ∈ squares K A) : f a ∈ squares K B := by
  change a ∈ Algebra.adjoin K _ at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨a, rfl⟩ := ha
    rw [map_pow]
    exact sq_mem K _
  | algebraMap k => rw [f.commutes]; exact (squares K B).algebraMap_mem k
  | add a b _ _ ha hb => rw [map_add]; exact (squares K B).add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact (squares K B).mul_mem ha hb

theorem eq_on_squares (x y : A →ₐ[K] B) (h : ∀ a, x a ^ 2 = y a ^ 2)
    {a : A} (ha : a ∈ squares K A) : x a = y a := by
  change a ∈ Algebra.adjoin K _ at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨a, rfl⟩ := ha
    rw [map_pow, h, map_pow]
  | algebraMap k => rw [x.commutes, y.commutes]
  | add a b _ _ ha hb => rw [map_add, ha, hb, map_add]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb, map_mul]

namespace Squares

open Classical in
/-- Discard all monomials with some odd exponent. -/
def evenPart : MvPolynomial ι K →ₗ[K] MvPolynomial ι K :=
  (basisMonomials ι K).constr K fun d => if parity d = 0 then monomial d 1 else 0

open Classical in
theorem evenPart_monomial (d : ι →₀ ℕ) (c : K) :
    evenPart (monomial d c) = if parity d = 0 then monomial d c else 0 := by
  have he : (basisMonomials ι K).repr (monomial d c) = Finsupp.single d c := rfl
  rw [evenPart, Module.Basis.constr_apply, he, Finsupp.sum_single_index (by simp)]
  split
  · rw [smul_monomial, smul_eq_mul, mul_one]
  · rw [smul_zero]

theorem evenPart_one : evenPart (1 : MvPolynomial ι K) = 1 := by
  classical
  have h : (1 : MvPolynomial ι K) = monomial 0 1 := by rw [monomial_zero', map_one]
  rw [h, evenPart_monomial, ite_eq_left (by ext; rfl)]

theorem evenPart_mem (f : MvPolynomial ι K) : evenPart f ∈ squares K (MvPolynomial ι K) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (squares K _).add_mem hf hg
  | monomial d c =>
    rw [evenPart_monomial]
    split
    next h =>
      have hd := half_parity d
      rw [h, add_zero] at hd
      have he : monomial d c = c • (monomial (half d) (1 : K)) ^ 2 := by
        rw [sq, monomial_mul_monomial, hd, smul_monomial, smul_eq_mul, one_mul, mul_one]
      rw [he]
      exact (squares K _).smul_mem (sq_mem K _) _
    next => exact (squares K _).zero_mem

variable [CharP K 2]

theorem evenPart_project (x y : MvPolynomial ι K) :
    evenPart (x ^ 2 * y) = x ^ 2 * evenPart y := by
  classical
  induction x using MvPolynomial.induction_on' with
  | add x z hx hz => rw [AffineGroup.add_sq K, add_mul, map_add, hx, hz, add_mul]
  | monomial e a =>
    induction y using MvPolynomial.induction_on' with
    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
    | monomial d b =>
      rw [sq, monomial_mul_monomial, monomial_mul_monomial, evenPart_monomial,
        parity_add, evenPart_monomial]
      split
      · rw [monomial_mul_monomial]
      · rw [mul_zero]

variable {p : MvPolynomial ι K →ₐ[K] A} (s : SquareLift p)

theorem evenPart_congr {x y : MvPolynomial ι K}
    (h : Ideal.Quotient.mk (squareIdeal (RingHom.ker p)) x = Ideal.Quotient.mk _ y) :
    p (evenPart x) = p (evenPart y) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  let J := RingHom.ker p
  have hxy : x - y ∈ squareIdeal J := Ideal.Quotient.eq.mp h
  generalize x - y = a at hxy ⊢
  change a ∈ Submodule.span _ _ at hxy
  have h' : ∀ z, p (evenPart (a * z)) = 0 := by
    induction hxy using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b, hb, rfl⟩ := ha
      intro z
      rw [evenPart_project, map_mul, map_pow, show p b = 0 from hb, sq, zero_mul, zero_mul]
    | zero => intro z; rw [zero_mul, map_zero, map_zero]
    | add a b _ _ ha hb => intro z; rw [add_mul, map_add, map_add, ha, hb, add_zero]
    | smul c a _ ha => intro z; rw [smul_eq_mul, mul_comm c, mul_assoc, ha]
  simpa only [mul_one] using h' 1

def retract : A →ₗ[K] A where
  toFun a := p (evenPart (s.rep a))
  map_add' x y := by
    refine (evenPart_congr (p := p) (x := s.rep (x+y)) (y := s.rep x + s.rep y) ?_).trans ?_
    · rw [s.represents, map_add, map_add, s.represents, s.represents]
    · rw [map_add, map_add]
  map_smul' c a := by
    refine (evenPart_congr (p := p) (x := s.rep (c • a)) (y := c • s.rep a) ?_).trans ?_
    · change Ideal.Quotient.mkₐ K _ _ = Ideal.Quotient.mkₐ K _ _
      rw [map_smul]
      exact (s.represents _).trans ((map_smul s.lift c a).trans (congrArg (c • ·) (s.represents _).symm))
    · rw [map_smul, map_smul, RingHom.id_apply]

theorem retract_one : retract s 1 = 1 := by
  refine (evenPart_congr (p := p) (x := s.rep 1) (y := 1) ?_).trans ?_
  · rw [s.represents, map_one, map_one]
  · rw [evenPart_one, map_one]

theorem retract_project (a b : A) : retract s (a ^ 2 * b) = a ^ 2 * retract s b := by
  refine (evenPart_congr (p := p) (x := s.rep (a ^ 2 * b))
    (y := s.rep a ^ 2 * s.rep b) ?_).trans ?_
  · rw [s.represents, map_mul, map_pow, map_mul, map_pow, s.represents, s.represents]
  · rw [evenPart_project, map_mul, map_pow, s.section_eq]
    rfl

theorem retract_smul (a : A) (ha : a ∈ squares K A) (b : A) :
    retract s (a * b) = a * retract s b := by
  change a ∈ Algebra.adjoin K _ at ha
  induction ha using Algebra.adjoin_induction generalizing b with
  | mem x hx => obtain ⟨x, rfl⟩ := hx; exact retract_project _ _ _
  | algebraMap c => rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_mul]
  | mul x y _ _ hx hy => rw [mul_assoc, hx, hy, mul_assoc]

def projection : A →ₗ[squares K A] squares K A where
  toFun a := ⟨retract s a, map_mem_squares p (evenPart_mem _)⟩
  map_add' x y := Subtype.ext (map_add (retract s) x y)
  map_smul' c a := Subtype.ext (retract_smul s c c.property a)

theorem projection_one : projection s 1 = 1 := Subtype.ext (retract_one s)

end Squares

open Algebra.TensorProduct

theorem equalizer_of_split (S : Subalgebra K A) (f : A →ₗ[S] S) (hf : f 1 = 1)
    {a : A} (h : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : A →ₐ[K] R),
      (∀ c : S, x c = y c) → x a = y a) : a ∈ S := by
  let R := A ⊗[S] A
  let x : A →ₐ[K] R := includeLeft
  let y : A →ₐ[K] R := (includeRight (R := S) (A := A) (B := A)).restrictScalars K
  have he : a ⊗ₜ[S] (1 : A) = (1 : A) ⊗ₜ[S] a := h R x y (fun c => by
    have e := TensorProduct.smul_tmul (R := S) c (1 : A) (1 : A)
    simp only [Algebra.smul_def, mul_one] at e
    exact e)
  have ht := congrArg (fun z => TensorProduct.rid S A (f.lTensor A z)) he
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hf, one_smul] at ht
  rw [ht, Algebra.smul_def, mul_one]
  exact (f a).property

namespace AffineGroup
variable {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]

theorem Smooth.squares_iff (s : G.Smooth) (a : A) :
    a ∈ squares K A ↔ ∀ (R : Type) [CommRing R] [Algebra K R] (x y : A →ₐ[K] R),
      (∀ c, x c ^ 2 = y c ^ 2) → x a = y a := by
  refine ⟨fun ha _ _ _ x y h => eq_on_squares x y h ha, ?_⟩
  intro h
  obtain ⟨_, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType K A)
  obtain ⟨r⟩ := s.squareLift p hp
  refine equalizer_of_split _ (Squares.projection r) (Squares.projection_one r) ?_
  intro R _ _ x y hxy
  apply h R x y
  intro c
  rw [← map_pow, ← map_pow]
  exact hxy ⟨c^2, sq_mem K c⟩

end AffineGroup
end
end CharTwo
