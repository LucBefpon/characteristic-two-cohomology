import CharTwo.SymbolRegular
import CharTwo.Squares

/-!
# Untwisting the top coefficients

For any fixed functional, the matrix coefficients of regular square
functions are squares. The opposite-Borel character law descends through
the injective Frobenius on the ground field. A basis argument bounds the
dimension of the resulting space by the dimension before squaring.
-/
namespace CharTwo
open Symbol Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A H Λ : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]

/-- Over a perfect ground field, relative squares admit ordinary square roots. -/
theorem squares_root (perfect : ∀ x : K, ∃ y, y^2 = x) {a : A} (ha : a ∈ squares K A) :
    ∃ b, b^2 = a := by
  change a ∈ Algebra.adjoin K _ at ha
  induction ha using Algebra.adjoin_induction with
  | mem _ ha => exact ha
  | algebraMap k =>
    obtain ⟨y,rfl⟩ := perfect k
    exact ⟨_,(map_pow (algebraMap K A) y 2).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨_,AffineGroup.add_sq K a b⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨_,mul_pow a b 2⟩

theorem rank_of_squares (V U : Submodule K (H → K)) [Module.Finite K U]
    (h : ∀ x ∈ V, ∃ y ∈ U, y^2 = x) :
    Module.Finite K V ∧ Module.finrank K V ≤ Module.finrank K U := by
  let b := Module.finBasis K U
  let f : U →ₗ[K] H → K := b.constr K fun i => (b i).val ^ 2
  have hr : V ≤ f.range := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := h x hx
    let v : U := ⟨y,hy⟩
    refine ⟨∑ i, (b.repr v i)^2 • b i, ?_⟩
    have hv : ∑ i, (b.repr v i) • (b i).val = y := by
      have he := congrArg U.subtype (b.sum_repr v)
      rw [map_sum] at he
      simpa only [map_smul, Submodule.subtype_apply] using he
    conv_rhs => rw [← hv]
    funext t
    rw [map_sum, Finset.sum_apply, Pi.pow_apply, Finset.sum_apply, ← frobenius_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : f (b i) = (b i).val ^ 2 := b.constr_basis K _ i
    rw [map_smul, he, Pi.smul_apply, Pi.pow_apply, Pi.smul_apply, frobenius_def, smul_pow]
  exact ⟨Module.Finite.of_injective (Submodule.inclusion hr) (Submodule.inclusion_injective hr),
    (Submodule.finrank_mono hr).trans f.finrank_range_le⟩

namespace AffineGroup
variable {G : AffineGroup K A} {W : Weights K (G.Point K) Λ}

/-- The operator on the second factor preserves the image of Frobenius. -/
theorem Dual.op_square (u : G.Dual) (b : A) : u.op (b^2) ∈ squares K A := by
  rw [op_apply, map_pow]
  generalize G.Δ b = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs =>
    rw [AffineGroup.add_sq K, map_add]
    exact (squares K A).add_mem ht hs
  | tmul x y =>
    rw [tmul_pow, pair_tmul, LinearMap.id_apply, scalar_apply]
    exact (squares K A).mul_mem (sq_mem K x) ((squares K A).algebraMap_mem _)

theorem matrix_square (perfect : ∀ x : K, ∃ y, y^2 = x) (d : W.Split G.regularL)
    (e : A →ₗ[K] K) (i : Λ) {a : A} (ha : a ∈ squares K A) :
    ∃ b : A, G.regular b ^ 2 = d.matrix e i a := by
  obtain ⟨y,rfl⟩ := squares_root perfect ha
  let u := Dual.ofLin G (e.comp (d.proj i))
  obtain ⟨b,hb⟩ := squares_root perfect (u.op_square y)
  exact ⟨b, by rw [← map_pow, hb, matrix_regular]⟩

/-- Descent of the transformation law through Frobenius. -/
theorem induced_square {i j : Λ} (he : ∀ t ∈ W.torus, W.χ i t = W.χ j t ^ 2)
    (b : A) (hx : G.regular b ^ 2 ∈ G.Induced W i) : G.regular b ∈ G.Induced W j := by
  refine ⟨⟨b,rfl⟩, ?_, ?_⟩
  · intro g u hu
    exact frobenius_inj K 2 (hx.2.1 g u hu)
  · intro g t ht
    apply frobenius_inj K 2
    rw [frobenius_def, frobenius_def, mul_pow, ← he t ht]
    exact hx.2.2 g t ht

open Weights.Split.Peaks

variable {d : W.Split G.regularL} {Y : Submodule K A} {e : A →ₗ[K] K}

/-- Each doubled row has dimension at most that of the ordinary induced module. -/
theorem row_bound (perfect : ∀ x : K, ∃ y, y^2 = x) (r : Doubled W)
    (down : d.Lowers) (hsq : ∀ a ∈ Y, a ∈ squares K A)
    (e : A →ₗ[K] K) (n : ℕ) (i : r.Index n)
    [Module.Finite K (G.Induced W (r.half n i))] :
    Module.Finite K (row d e Y r.toRows n i).range ∧
      Module.finrank K (row d e Y r.toRows n i).range ≤
      Module.finrank K (G.Induced W (r.half n i)) := by
  apply rank_of_squares
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,hb⟩ := matrix_square perfect d e (r.wt n i) (hsq _ a.property.1)
  refine ⟨_,induced_square (r.double n i) b ?_,hb⟩
  rw [hb]
  apply matrix_induced down
  rw [r.height, ← heightCut_succ]
  exact a.property.2

/-- The untwisted upper count for any stable space of regular squares. -/
theorem upper_count (perfect : ∀ x : K, ∃ y, y^2 = x) (r : Doubled W)
    (down : d.Lowers) (hsq : ∀ a ∈ Y, a ∈ squares K A)
    (p : d.Peaks r.toRows Y e) [∀ n i, Module.Finite K (G.Induced W (r.half n i))]
    (n : ℕ) :
    Module.Finite K (d.layer Y n) ∧
      Module.finrank K (d.layer Y n) ≤
        ∑ m ∈ Finset.range n, ∑ i, Module.finrank K (G.Induced W (r.half m i)) :=
  p.count (fun m i => Module.finrank K (G.Induced W (r.half m i)))
    (fun m i => row_bound perfect r down hsq e m i) n

end AffineGroup
end
end CharTwo
