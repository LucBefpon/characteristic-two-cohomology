import CharTwo.SymbolParityParameter

/-! # Centrality over a test ring from commutation on a dense family -/

noncomputable section
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  {G : AffineGroup K A}

/-- The coefficients in R can be separated by arbitrary K-linear forms,
even when R has nilpotents or infinite dimension over K. -/
theorem commute_of_dense (z : G.Point R)
    (hd : ∀ a : A, (∀ g : G.Point K, Commute z (base R g) → g.eval a = 0) → a = 0)
    (x : G.Point R) : Commute z x := by
  let u : G.Point (R ⊗[K] A) := Point.extend includeLeft z
  let v : G.Point (R ⊗[K] A) := ⟨includeRight⟩
  have hu (g : G.Point R) :
      Point.extend (productMap (AlgHom.id K R) g.eval) u = z := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change productMap (AlgHom.id K R) g.eval (z.eval a ⊗ₜ[K] 1) = _
    rw [productMap_apply_tmul,map_one,mul_one]
    rfl
  have hv (g : G.Point R) :
      Point.extend (productMap (AlgHom.id K R) g.eval) v = g := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change productMap (AlgHom.id K R) g.eval (1 ⊗ₜ[K] a) = _
    rw [productMap_apply_tmul,map_one,one_mul]
  have H : u*v = v*u := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply slice_ext
    intro φ
    apply sub_eq_zero.mp
    apply hd
    intro g hg
    rw [map_sub]
    apply sub_eq_zero.mpr
    change g.eval.toLinearMap (slice φ _) = g.eval.toLinearMap (slice φ _)
    rw [← slice_exchange,← slice_exchange,← specialize_apply,← specialize_apply]
    apply congrArg φ
    rw [← Point.extend_eval,← Point.extend_eval,map_mul,map_mul]
    change ((Point.extend (productMap (AlgHom.id K R) (base R g).eval) u) *
        (Point.extend (productMap (AlgHom.id K R) (base R g).eval) v)).eval a = _
    unfold specialize
    rw [hu,hv,hg.eq]
  have Hx := congrArg (Point.extend (productMap (AlgHom.id K R) x.eval)) H
  rw [map_mul,map_mul,hu,hv] at Hx
  exact Hx

end CharTwo.AffineGroup
