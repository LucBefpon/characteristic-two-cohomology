import CharTwo.Infinitesimal
import CharTwo.Squares

/-!
# Right translations, matrix coefficients and relative Frobenius

For any smooth finite type affine group in characteristic two, invariance
under translation by its first kernel cuts out the image of the relative
Frobenius. A representation factors through that Frobenius exactly when
the Lie algebra acts trivially. This includes infinite-dimensional
rational representations over imperfect fields.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A M R : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
  [CommRing R] [Algebra K R] {G : AffineGroup K A}

theorem inFirst_inv_mul {x y : G.Point R} (h : ∀ a, x.eval a ^ 2 = y.eval a ^ 2)
    [CharP K 2] : G.InFirst (x⁻¹ * y) := by
  intro a
  have he := G.mul_sq_congr (x := x⁻¹) (y := y) (x' := x⁻¹) (y' := x)
    (fun _ => rfl) (fun a => (h a).symm) a
  rw [inv_mul_cancel] at he
  exact he

section
variable [CharP K 2]

theorem Smooth.translation_iff [Algebra.FiniteType K A] (s : G.Smooth) (a : A) :
    a ∈ squares K A ↔ ∀ (S : Type) [CommRing S] [Algebra K S] (x y : G.Point S),
      G.InFirst y → (x * y).eval a = x.eval a := by
  rw [s.squares_iff]
  constructor
  · intro h S _ _ x y hy
    apply h
    intro c
    have he := G.mul_sq_congr (x := x) (y := y) (x' := x) (y' := 1) (fun _ => rfl) hy c
    rwa [mul_one] at he
  · intro h S _ _ f g he
    let x : G.Point S := ⟨f⟩
    let y : G.Point S := ⟨g⟩
    have h' := h S x (x⁻¹ * y) (inFirst_inv_mul he)
    rw [mul_inv_cancel_left] at h'
    exact h'.symm

theorem first_eq_on_squares {a : A} (ha : a ∈ squares K A) :
    G.π a = algebraMap K G.First (G.ε a) :=
  eq_on_squares G.π ((1 : G.Point G.First).eval) (G.π_sq) ha

end

namespace Representation
variable (V : G.Representation M)

/-- Matrix coefficients for an arbitrary rational representation. -/
def coeff (u : M →ₗ[K] K) : M →ₗ[K] A := (CharTwo.slice u).comp V.coact

theorem coeff_eval (u : M →ₗ[K] K) (v : G.Dual) (m : M) :
    v.lin (coeff V u m) = u (V.action v m) := by
  rw [Bar.FiniteGroup.Comodule.action_apply, coeff, LinearMap.comp_apply]
  generalize V.coact m = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul x a =>
    rw [slice_tmul, Bar.FiniteGroup.slice_simple, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem dual_ext {x y : M} (h : ∀ u : M →ₗ[K] K, u x = u y) : x = y := by
  let b := Module.Basis.ofVectorSpace K M
  exact b.ext_elem fun i => h (b.coord i)

theorem coeff_comul (u : M →ₗ[K] K) (m : M) :
    G.Δ (coeff V u m) = (coeff V u).rTensor A (V.coact m) := by
  apply slice_ext
  intro v
  apply dual_ext (K := K)
  intro w
  have h : w (CharTwo.slice v (G.Δ (coeff V u m))) =
      (Dual.ofLin G v * Dual.ofLin G w).lin (coeff V u m) := by
    rw [Dual.mul_apply]
    generalize G.Δ (coeff V u m) = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rw [slice_tmul, map_smul, smul_eq_mul, pair_tmul, Dual.lin_ofLin, Dual.lin_ofLin]
  rw [h, coeff_eval, map_mul, mul_apply_eq_comp, ← coeff_eval, Dual.lin_ofLin,
    CharTwo.slice_map]
  have e : w (CharTwo.slice (v.comp (coeff V u)) (V.coact m)) =
      v (coeff V u (V.action (Dual.ofLin G w) m)) := by
    rw [Bar.FiniteGroup.Comodule.action_apply]
    generalize V.coact m = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x a =>
      rw [slice_tmul, map_smul, Bar.FiniteGroup.slice_simple, map_smul, map_smul,
        LinearMap.comp_apply, Dual.lin_ofLin, smul_eq_mul, smul_eq_mul, mul_comm]
  exact e.symm

theorem coeff_counit (u : M →ₗ[K] K) (m : M) : G.ε (coeff V u m) = u m := by
  have e := coeff_eval V u 1 m
  rw [map_one, one_apply_eq_self] at e
  exact e

/-- The scheme-theoretic factorization criterion in matrix coefficients. -/
def FactorsFrobenius : Prop := ∀ m u, coeff V u m ∈ squares K A

variable [CharP K 2]

theorem fixed_of_coeffs {m : M} (h : ∀ u, coeff V u m ∈ squares K A) : FirstFixed V m := by
  apply CharTwo.slice_ext
  intro u
  change CharTwo.slice u (G.π.toLinearMap.lTensor M (V.coact m)) = _
  rw [← slice_natural, slice_tmul]
  change G.π (coeff V u m) = _
  rw [first_eq_on_squares (h u), coeff_counit, Algebra.smul_def, mul_one]

omit [CharP K 2] in
theorem first_coeff {m : M} (h : FirstFixed V m) (u : M →ₗ[K] K) :
    G.π.toLinearMap.lTensor A (G.Δ (coeff V u m)) = coeff V u m ⊗ₜ[K] (1 : G.First) := by
  rw [coeff_comul]
  have e (t : M ⊗[K] A) :
      G.π.toLinearMap.lTensor A ((coeff V u).rTensor A t) =
        (coeff V u).rTensor G.First (TensorProduct.map LinearMap.id G.π.toLinearMap t) := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul x a => rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
                        TensorProduct.map_tmul, LinearMap.rTensor_tmul]; rfl
  rw [e, show TensorProduct.map LinearMap.id G.π.toLinearMap (V.coact m) = _ from h,
    LinearMap.rTensor_tmul]

theorem fixed_coeff_right {m : M} (h : FirstFixed V m) (u : M →ₗ[K] K)
    (x y : G.Point R) (hy : G.InFirst y) :
    (x * y).eval (coeff V u m) = x.eval (coeff V u m) := by
  let p := (G.firstPoints R).symm ⟨y, hy⟩
  have e (t : A ⊗[K] A) :
      productMap x.eval y.eval t = productMap x.eval p (G.π.toLinearMap.lTensor A t) := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul a b => rw [LinearMap.lTensor_tmul, productMap_apply_tmul, productMap_apply_tmul]; rfl
  rw [Point.mul_eval, e, first_coeff V h, productMap_apply_tmul, map_one, mul_one]

variable [Algebra.FiniteType K A]

theorem fixed_iff_coeffs (s : G.Smooth) (m : M) :
    FirstFixed V m ↔ ∀ u, coeff V u m ∈ squares K A :=
  ⟨fun h u => (s.translation_iff _).mpr (fun _ _ _ => fixed_coeff_right V h u), fixed_of_coeffs V⟩

theorem factors_iff_first (s : G.Smooth) :
    FactorsFrobenius V ↔ ∀ m, FirstFixed V m :=
  forall_congr' (fun m => (fixed_iff_coeffs V s m).symm)

theorem factors_iff_lie (s : G.Smooth) :
    FactorsFrobenius V ↔ ∀ m, LieFixed V m := by
  rw [factors_iff_first V s]
  exact forall_congr' (fixed_iff_lie V)

end Representation
end
end CharTwo.AffineGroup
