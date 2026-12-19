import CharTwo.BarRelative

/-! # Test-algebra substitutions by multiplicative matrices are chain maps -/

namespace CharTwo.Bar.Relative
noncomputable section
open Cochain

variable {K V β R : Type} [Field K] [NonUnitalRing V] [Module K V]
    [Fintype β] [CommRing R] [Algebra K R] (b : Module.Basis β K V)
    (q : V →ₗ[K] β → R)

/-- Coefficient form of multiplicativity on the augmentation ideal. -/
def PreservesProduct : Prop :=
  ∀ x y j, q (x*y) j = ∑ i, ∑ k, q x i * q y k *
    algebraMap K R (b.coord j (b i * b k))

theorem product_expansion (h : PreservesProduct b q) (x y : V) (L : V →ₗ[K] R) :
    ∑ j, q (x*y) j * L (b j) =
    ∑ i, q x i * (∑ k, q y k * L (b i * b k)) := by
  have he (z : V) :
      ∑ j, algebraMap K R (b.coord j z) * L (b j) = L z := by
    simp only [← Algebra.smul_def, ← map_smul, ← map_sum]
    exact congrArg L (b.sum_repr z)
  simp only [h x y, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, he]

variable [IsScalarTower K V V] [SMulCommClass K V V]

def firstFace (x : V) (f : Cochain K V) := shift x (d K V f) - d K V (shift x f)

theorem firstFace_apply (x : V) (f : Cochain K V) (l : List V) :
    firstFace x f l = Raw.prepend x f.val l := by
  rw [firstFace, Cochain.sub_apply, shift_apply, d_cons, add_sub_cancel_left]

theorem firstFace_shift (x y : V) (f : Cochain K V) :
    shift y (firstFace x f) = shift (x*y) f :=
  Cochain.ext fun l => firstFace_apply x f (y::l)

theorem pull_firstFace (h : PreservesProduct b q) (u : R →ₗ[K] K)
    (x : V) (l : List V) (f : Cochain K V) :
    ∑ i, u (q x i * value b q l (firstFace (b i) f)) =
      Raw.prepend x (pull b q u f).val l := by
  cases l with
  | nil => simp [value_nil, firstFace_apply]
  | cons y l =>
    rw [Raw.prepend_cons, pull_apply, value_cons, ← map_sum]
    apply congrArg u
    let L : V →ₗ[K] R := {
      toFun z := value b q l (shift z f)
      map_add' x y := by rw [shift_add, map_add]
      map_smul' c x := by rw [shift_smul, map_smul]; rfl }
    simp only [value_cons, firstFace_shift]
    exact (product_expansion b q h x y L).symm

theorem pull_d (h : PreservesProduct b q) (u : R →ₗ[K] K) (f : Cochain K V) :
    pull b q u (d K V f) = d K V (pull b q u f) := by
  ext l
  induction l generalizing f u with
  | nil => rw [pull_apply, value_nil, d_nil, d_nil, map_zero, map_zero]
  | cons x l ih =>
    have he (i : β) : shift (b i) (d K V f) =
        d K V (shift (b i) f) + firstFace (b i) f :=
      (add_sub_cancel _ _).symm
    rw [d_cons, pull_shift, map_sum, sum_apply, ← pull_firstFace b q h, ← Finset.sum_add_distrib,
      pull_apply, value_cons, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ih, he, map_add, mul_add, map_add, pull_apply]
    rfl

theorem pull_cycle [CharP K 2] (h : PreservesProduct b q) (u : R →ₗ[K] K) (f : cycles K V) :
    pull b q u f.val ∈ cycles K V := by
  rw [mem_cycles, ← pull_d b q h, d_cycle]
  ext l
  rw [pull_apply, map_zero, map_zero, Cochain.zero_apply]

end
end CharTwo.Bar.Relative
