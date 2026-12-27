import PhaseTwo.ResidualFactorLaurent

/-!
# Uniform descent of squares along the factorization map
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

open scoped TensorProduct
open Algebra.TensorProduct

/-- A family over the two split tori and the fixed group. -/
structure FactorFamily (θ : N.Hom N) (p q : ℕ) where
  val : ∀ {R : Type} [CommRing R] [Algebra K R],
    (Fin p → Rˣ) → (Fin q → Rˣ) → (Hull.scheme (fixed θ)).Point R → N.Point R

/-- Each coordinate function has a square that is regular on the target of the
factorization. The same representative works on every test algebra. -/
def RecoversSquares [Infinite K] (c : CocharacterForm F w π ρ)
    (U : N.Torus F.rank) (θ : N.Hom N)
    (x : FactorFamily θ (a_w w) (s-a_w w)) : Prop :=
  ∀ g : B, ∃ f : B, ∀ {R : Type} [CommRing R] [Algebra K R]
    (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) (m : (Hull.scheme (fixed θ)).Point R),
      (c.factor U θ a b m).eval f = ((x.val a b m).eval g)^2

namespace RecoversSquares

variable [Infinite K] {c : CocharacterForm F w π ρ}
    {x y : FactorFamily θ (a_w w) (s-a_w w)}

theorem self (c : CocharacterForm F w π ρ) (U : N.Torus F.rank) (θ : N.Hom N) :
    RecoversSquares c U θ ⟨fun a b m => c.factor U θ a b m⟩ := by
  intro g
  exact ⟨g^2,fun a b m => map_pow (c.factor U θ a b m).eval g 2⟩

theorem inv (h : RecoversSquares c U θ x) :
    RecoversSquares c U θ ⟨fun a b m => (x.val a b m)⁻¹⟩ :=
  fun g => h (N.σ g)

theorem comp (h : RecoversSquares c U θ x) (φ : N.Hom N) :
    RecoversSquares c U θ ⟨fun a b m => φ.point (x.val a b m)⟩ :=
  fun g => h (φ.pull g)

theorem mul [CharP K 2] (hx : RecoversSquares c U θ x) (hy : RecoversSquares c U θ y) :
    RecoversSquares c U θ ⟨fun a b m => x.val a b m * y.val a b m⟩ := by
  intro g
  suffices ∀ t : B ⊗[K] B, ∃ f : B, ∀ {R : Type} [CommRing R] [Algebra K R]
      (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) (m : (Hull.scheme (fixed θ)).Point R),
        (c.factor U θ a b m).eval f =
          (productMap (x.val a b m).eval (y.val a b m).eval t)^2 from this (N.Δ g)
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul i j =>
    obtain ⟨u,hu⟩ := hx i
    obtain ⟨v,hv⟩ := hy j
    refine ⟨u*v,?_⟩
    intro R _ _ a b m
    rw [map_mul,hu,hv,productMap_apply_tmul,mul_pow]
  | add i j hi hj =>
    obtain ⟨u,hu⟩ := hi
    obtain ⟨v,hv⟩ := hj
    refine ⟨u+v,?_⟩
    intro R _ _ a b m
    rw [map_add,hu,hv,map_add,AffineGroup.add_sq K]

end RecoversSquares

end
end PhaseTwo.Residual

