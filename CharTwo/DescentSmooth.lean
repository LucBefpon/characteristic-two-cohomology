import CharTwo.ScalarReductive
import CharTwo.ScalarExtension

/-!
# Descent of formal smoothness along an arbitrary extension of fields

On elements reducing to ground-field elements, a normalized linear
functional on the coefficient field preserves products. The error
term is quadratic in elements of the square-zero ideal. Applying
this observation to a lifted algebra map gives a lift before base change.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Algebra.TensorProduct

variable {K L A R S : Type} [Field K] [Field L] [Algebra K L]
  [CommRing A] [Algebra K A] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

namespace Thickening

def extend (L : Type) [Field L] [Algebra K L] (p : R →ₐ[K] S) :
    L ⊗[K] R →ₐ[L] L ⊗[K] S := Algebra.TensorProduct.map (AlgHom.id L L) p

variable (p : R →ₐ[K] S)

theorem extend_tmul (c : L) (x : R) :
    extend L p (c ⊗ₜ[K] x) = c ⊗ₜ[K] p x := rfl

theorem extend_onto (hp : Function.Surjective p) :
    Function.Surjective (extend L p) := by
  intro y
  induction y using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,map_add _ _ _⟩
  | tmul c y =>
    obtain ⟨x,rfl⟩ := hp y
    exact ⟨c ⊗ₜ[K] x,rfl⟩

theorem slice_extend (u : L →ₗ[K] K) (x : L ⊗[K] R) :
    p (slice u x) = slice u (extend L p x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c x => rw [extend_tmul,slice_tmul,slice_tmul,map_smul]

variable (hz : ∀ x y : R, p x = 0 → p y = 0 → x*y = 0)

include hz in
theorem extend_small (x y : L ⊗[K] R) (hx : extend L p x = 0)
    (hy : extend L p y = 0) : x*y = 0 := by
  obtain ⟨s,hs⟩ := Scalar.tensor_sum K L x
  obtain ⟨t,ht⟩ := Scalar.tensor_sum K L y
  conv_lhs => rw [← hs,← ht,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [tmul_mul_tmul,hz _ _ (by rw [slice_extend,hx,map_zero])
    (by rw [slice_extend,hy,map_zero]),TensorProduct.tmul_zero]

theorem slice_mul (u : L →ₗ[K] K) (a : R) (x : L ⊗[K] R) :
    slice u (((1 : L) ⊗ₜ[K] a) * x) = a * slice u x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
  | tmul c x => rw [tmul_mul_tmul,one_mul,slice_tmul,slice_tmul,mul_smul_comm]

include hz in
theorem slice_product {u : L →ₗ[K] K} (hu : u 1 = 1)
    (x y : L ⊗[K] R) {a b : R} (hx : extend L p x = (1 : L) ⊗ₜ[K] p a)
    (hy : extend L p y = (1 : L) ⊗ₜ[K] p b) :
    slice u (x*y) = slice u x * slice u y := by
  have h := extend_small p hz (x - (1 : L) ⊗ₜ[K] a) (y - (1 : L) ⊗ₜ[K] b)
    (by rw [map_sub,extend_tmul,hx,sub_self]) (by rw [map_sub,extend_tmul,hy,sub_self])
  have k := hz (slice u x - a) (slice u y - b)
    (by rw [map_sub,slice_extend,hx,slice_tmul,hu,one_smul,sub_self])
    (by rw [map_sub,slice_extend,hy,slice_tmul,hu,one_smul,sub_self])
  have e := congrArg (slice u) h
  rw [sub_mul,mul_sub,mul_comm x ((1 : L) ⊗ₜ[K] b),map_sub,map_sub,slice_mul,slice_mul,map_sub,
    slice_tmul,hu,one_smul,map_zero] at e
  rw [sub_mul,mul_sub,mul_comm (slice u x) b] at k
  exact sub_left_inj.mp (sub_left_inj.mp (e.trans k.symm))

end Thickening

namespace AffineGroup
variable {G : AffineGroup K A}

theorem Smooth.descend (s : (G.extendField L).Smooth) : G.Smooth := by
  intro R S _ _ _ _ p hp hz f
  obtain ⟨g,hg⟩ := s (Thickening.extend L p) (Thickening.extend_onto p hp)
    (Thickening.extend_small p hz) (Thickening.extend L f)
  let t : A →ₐ[K] L ⊗[K] R := Scalar.restrict L g
  have ht (a : A) : Thickening.extend L p (t a) = (1 : L) ⊗ₜ[K] f a :=
    DFunLike.congr_fun hg ((1 : L) ⊗ₜ[K] a)
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := L))
  have h1 : slice u (t 1) = 1 := by
    rw [map_one, Algebra.TensorProduct.one_def,slice_tmul,hu,one_smul]
  have hm (a b : A) : slice u (t (a*b)) = slice u (t a) * slice u (t b) := by
    obtain ⟨x,hx⟩ := hp (f a)
    obtain ⟨y,hy⟩ := hp (f b)
    rw [map_mul]
    exact Thickening.slice_product p hz hu _ _ (a := x) (b := y)
      (by rw [ht,hx]) (by rw [ht,hy])
  refine ⟨AlgHom.ofLinearMap ((slice u).comp t.toLinearMap) h1 hm,AlgHom.ext fun a => ?_⟩
  change p (slice u (t a)) = f a
  rw [Thickening.slice_extend,ht,slice_tmul,hu,one_smul]

theorem smooth_iff_extend (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    G.Smooth ↔ (G.extendField L).Smooth :=
  ⟨Smooth.extendField L,Smooth.descend⟩

end AffineGroup
end
end CharTwo
