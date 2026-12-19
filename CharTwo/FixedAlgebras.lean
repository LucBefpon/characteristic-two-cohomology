import CharTwo.AffineAction

/-! # Invariant subalgebras in affine actions -/
namespace CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] {G : AffineGroup K A} (X : G.AlgebraAction B)

theorem slice_product (v : G.lie) (s t : B ⊗[K] A) :
    Bar.FiniteGroup.slice v.val.lin (s * t) =
      Bar.FiniteGroup.slice G.ε.toLinearMap s * Bar.FiniteGroup.slice v.val.lin t +
      Bar.FiniteGroup.slice G.ε.toLinearMap t * Bar.FiniteGroup.slice v.val.lin s := by
  induction s using TensorProduct.inductionOn with
  | add s u hs hu =>
    rw [add_mul, map_add, hs, hu, map_add, map_add, add_mul, mul_add, add_add_add_comm]
  | tmul b a =>
    induction t using TensorProduct.inductionOn with
    | add s u hs hu =>
      rw [mul_add, map_add, hs, hu, map_add, map_add, add_mul, mul_add, add_add_add_comm]
    | tmul d c =>
      have h := (show v.val.Primitive from v.property) a c
      simp only [tmul_mul_tmul, Bar.FiniteGroup.slice_simple, h, map_add, AlgHom.toLinearMap_apply,
        Algebra.smul_def, map_mul]
      ring

theorem lie_product (v : G.lie) (b c : B) :
    X.rep.action v.val (b*c) = b * X.rep.action v.val c + c * X.rep.action v.val b := by
  change Bar.FiniteGroup.slice v.val.lin (X.ρ (b*c)) = _
  rw [map_mul, slice_product, X.counit, X.counit]
  rfl

/-- The infinitesimal action on the coordinate algebra really is by derivations. -/
def deriv (v : G.lie) : Derivation K B B where
  toLinearMap := X.rep.action v.val
  map_one_eq_zero' := by
    change Bar.FiniteGroup.slice v.val.lin (X.ρ 1) = 0
    rw [map_one]
    change Bar.FiniteGroup.slice v.val.lin ((1 : B) ⊗ₜ[K] (1 : A)) = 0
    rw [Bar.FiniteGroup.slice_simple, Dual.Primitive.one v.property, zero_smul]
  leibniz' := X.lie_product v

def lieInvariants : Subalgebra K B where
  carrier := {b | ∀ v : G.lie, X.deriv v b = 0}
  algebraMap_mem' c v := (X.deriv v).map_algebraMap c
  zero_mem' v := map_zero (X.deriv v)
  one_mem' v := (X.deriv v).map_one_eq_zero
  add_mem' {x y} hx hy v := by rw [map_add, hx v, hy v, add_zero]
  mul_mem' {x y} hx hy v := by rw [Derivation.leibniz, hx v, hy v, smul_zero, smul_zero, add_zero]

/-- Fixing every test point of the first Frobenius kernel. -/
def firstInvariants : Subalgebra K B where
  carrier := {b | ∀ (R : Type) [CommRing R] [Algebra K R] (p : B →ₐ[K] R) (g : G.Point R),
      G.InFirst g → X.point p g b = p b}
  algebraMap_mem' c _ _ _ p g _ := ((X.point p g).commutes c).trans (p.commutes c).symm
  zero_mem' _ _ _ p _ _ := (map_zero _).trans (map_zero p).symm
  one_mem' _ _ _ p _ _ := (map_one _).trans (map_one p).symm
  add_mem' {x y} hx hy R _ _ p g hg := by rw [map_add, hx R p g hg, hy R p g hg, map_add]
  mul_mem' {x y} hx hy R _ _ p g hg := by rw [map_mul, hx R p g hg, hy R p g hg, map_mul]

theorem mem_lie (x : B) :
    x ∈ X.lieInvariants ↔ Representation.LieFixed X.rep x := Iff.rfl

theorem mem_first (b : B) :
    b ∈ X.firstInvariants ↔ ∀ (R : Type) [CommRing R] [Algebra K R] (p : B →ₐ[K] R) (g : G.Point R),
      G.InFirst g → X.point p g b = p b := Iff.rfl

variable [CharP K 2]

theorem mem_first_iff (b : B) : b ∈ X.firstInvariants ↔ Representation.FirstFixed X.rep b := by
  change _ ↔ TensorProduct.map LinearMap.id G.π.toLinearMap (X.ρ b) = b ⊗ₜ[K] (1 : G.First)
  rw [mem_first]
  constructor
  · intro h
    let R := B ⊗[K] G.First
    let g : G.Point R := ⟨includeRight.comp G.π⟩
    have hg : G.InFirst g := by
      intro a
      change (includeRight (A := B) (G.π a))^2 = _
      rw [← map_pow, G.π_sq, map_pow, AlgHom.commutes]
    refine Eq.trans ?_ (h R includeLeft g hg)
    rw [point_def]
    generalize X.ρ b = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x y =>
      rw [TensorProduct.map_tmul, productMap_apply_tmul]
      change x ⊗ₜ[K] G.π y = (x ⊗ₜ[K] (1 : G.First)) * ((1 : B) ⊗ₜ[K] G.π y)
      rw [tmul_mul_tmul, mul_one, one_mul]
  · intro h R _ _ p g hg
    let q := (G.firstPoints R).symm ⟨g, hg⟩
    have e (t : B ⊗[K] A) :
        productMap p g.eval t = productMap p q (TensorProduct.map LinearMap.id G.π.toLinearMap t) := by
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => rw [TensorProduct.map_tmul, productMap_apply_tmul, productMap_apply_tmul]; rfl
    rw [point_def, e, h, productMap_apply_tmul, map_one, mul_one]

theorem squares_le : squares K B ≤ X.firstInvariants := by
  apply Algebra.adjoin_le
  rintro _ ⟨b, rfl⟩
  change b ^ 2 ∈ X.firstInvariants
  rw [mem_first]
  intro R _ _ p g hg
  rw [map_pow, map_pow, point_def]
  conv_rhs => rw [← DFunLike.congr_fun (X.point_one p) b, point_def]
  generalize X.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, add_sq K, add_sq K, hu, hv]
  | tmul x y => rw [productMap_apply_tmul, productMap_apply_tmul, mul_pow, mul_pow, hg, Point.one_eval]

variable [Algebra.FiniteType K A]

theorem first_eq_lie : X.firstInvariants = X.lieInvariants := by
  ext b
  rw [mem_first_iff, Representation.fixed_iff_lie, mem_lie]

theorem first_deriv (b : B) :
    b ∈ X.firstInvariants ↔ ∀ v : G.lie, X.deriv v b = 0 := by
  rw [first_eq_lie]
  rfl

theorem fixed_coeffs (s : G.Smooth) (b : B) :
    b ∈ X.firstInvariants ↔ ∀ u, Representation.coeff X.rep u b ∈ squares K A := by
  rw [mem_first_iff, Representation.fixed_iff_coeffs _ s]

end
end CharTwo.AffineGroup.AlgebraAction
