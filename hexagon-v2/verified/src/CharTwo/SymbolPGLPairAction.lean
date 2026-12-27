import CharTwo.Untwist

/-!
# Detecting a two-coordinate coaction on arbitrary test algebras
-/
namespace CharTwo.PGL2.Pair
noncomputable section
set_option autoImplicit false
open AffineGroup Algebra.TensorProduct
open scoped TensorProduct
variable {K A T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing T] [Algebra K T]
  {G : AffineGroup K A} (Y : G.AlgebraAction T) (z x y : T) (a b : A)

theorem coefficients (sep : G.separating)
    (h : ∀ g : G.Point K, Y.act g z = g.eval a • x + g.eval b • y) :
    Y.ρ z = x ⊗ₜ[K] a + y ⊗ₜ[K] b := by
  apply sep.tensor
  intro g
  rw [map_add,Bar.FiniteGroup.slice_simple,Bar.FiniteGroup.slice_simple]
  have he := h g
  rw [AlgebraAction.act_apply] at he
  exact he

theorem test (sep : G.separating)
    (h : ∀ g : G.Point K, Y.act g z = g.eval a • x + g.eval b • y)
    {R : Type} [CommRing R] [Algebra K R] (p : T →ₐ[K] R) (g : G.Point R) :
    Y.point p g z = p x * g.eval a + p y * g.eval b := by
  rw [AlgebraAction.point_def,coefficients Y z x y a b sep h,map_add,
    productMap_apply_tmul,productMap_apply_tmul]

theorem test_square (sep : G.separating)
    (h : ∀ g : G.Point K, Y.act g z = (g.eval a)^2 • x + (g.eval b)^2 • y)
    {R : Type} [CommRing R] [Algebra K R] (p : T →ₐ[K] R) (g : G.Point R) :
    Y.point p g z = p x * (g.eval a)^2 + p y * (g.eval b)^2 := by
  have h' (u : G.Point K) : Y.act u z = u.eval (a^2) • x + u.eval (b^2) • y := by
    rw [map_pow,map_pow];exact h u
  rw [test _ _ _ _ _ _ sep h' p g,map_pow,map_pow]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  (s : G.Smooth) (hf : Representation.FactorsFrobenius Y.rep)

theorem untwist
    (h : ∀ g : G.Point K, Y.act g z = (g.eval a)^2 • x + (g.eval b)^2 • y)
    (g : G.Point K) :
    (Y.untwist s hf).act g (Untwist.of K T z) =
      g.eval a • Untwist.of K T x + g.eval b • Untwist.of K T y := by
  rw [AlgebraAction.untwist_act,Untwist.val_of,h,map_add,Untwist.smul_of,Untwist.smul_of]

theorem untwist_test
    (h : ∀ g : G.Point K, Y.act g z = (g.eval a)^2 • x + (g.eval b)^2 • y)
    {R : Type} [CommRing R] [Algebra K R] (p : Untwist K T →ₐ[K] R) (g : G.Point R) :
    (Y.untwist s hf).point p g (Untwist.of K T z) =
      p (Untwist.of K T x) * g.eval a + p (Untwist.of K T y) * g.eval b :=
  test _ _ _ _ a b (G.separating_of_smooth s) (untwist Y z x y a b s hf h) p g

end
end CharTwo.PGL2.Pair
