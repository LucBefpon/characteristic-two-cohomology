import PhaseTwo.ResidualFactorTruncate

/-!
# The centralizer as a regular direct product of varieties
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

namespace FactorUnits

variable [Infinite K] [CharP K 2] {c : CocharacterForm F w π ρ}
    (u : FactorUnits c (fixed θ) S) (sep : N.separating)
    (z : TorusPosition F w π U S θ) (f : Factors (fixed θ) S θ)
include u sep z f

theorem direct_recover (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ)
    (m : (Hull.scheme (fixed θ)).Point R) :
    evalUnits (c.direct U θ a b m) u.first = a ∧
    evalUnits (c.direct U θ a b m) u.second = b ∧
    (c.direct U θ a b m).eval.comp (u.core sep z f) = m.eval := by
  have hs := u.direct_A sep z f a
  have ht := u.direct_B sep z b
  have h₁ : evalUnits (c.direct U θ a b m) u.first = a := by
    rw [CocharacterForm.direct,u.first_spec.mul_test sep,u.first_spec.mul_test sep,
      u.first_spec.kills_test m,hs.1,ht.1,mul_one,mul_one]
  have h₂ : evalUnits (c.direct U θ a b m) u.second = b := by
    rw [CocharacterForm.direct,u.second_spec.mul_test sep,u.second_spec.mul_test sep,
      u.second_spec.kills_test m,hs.2,ht.2,mul_one,one_mul]
  refine ⟨h₁,h₂,?_⟩
  apply congrArg Point.eval (show (⟨_⟩ : (Hull.scheme (fixed θ)).Point R) = m from ?_)
  apply Hull.point_inj (fixed θ)
  refine (u.core_eval sep z f (c.direct U θ a b m)).trans ?_
  rw [strip,h₁,h₂,CocharacterForm.direct]
  group

omit [CharP K 2] in
theorem direct_eta (x : N.Point R) :
    c.direct U θ (evalUnits x u.first) (evalUnits x u.second)
      ⟨x.eval.comp (u.core sep z f)⟩ = x := by
  rw [CocharacterForm.direct,u.core_eval sep z f,strip]
  group

/-- This equivalence is functorial on arbitrary test algebras, including nonreduced ones.
Its inverse is the tuple of regular maps first, second and core. -/
def direct_equiv (R : Type) [CommRing R] [Algebra K R] :
    ((Fin (a_w w) → Rˣ) × (Fin (s-a_w w) → Rˣ) × (Hull.scheme (fixed θ)).Point R) ≃
      N.Point R where
  toFun x := c.direct U θ x.1 x.2.1 x.2.2
  invFun y := (evalUnits y u.first,evalUnits y u.second,⟨y.eval.comp (u.core sep z f)⟩)
  left_inv := by
    rintro ⟨a,b,m⟩
    obtain ⟨h₁,h₂,h₃⟩ := u.direct_recover sep z f a b m
    exact Prod.ext h₁ (Prod.ext h₂ (Point.ext h₃))
  right_inv := u.direct_eta sep z f

omit [CharP K 2] in
theorem twisted_core (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ)
    (m : (Hull.scheme (fixed θ)).Point R) :
    (Hull.incl (fixed θ)).point
      ⟨(c.factor U θ a b m).eval.comp (u.core sep z f)⟩ =
      (torusPoint U c.A a)⁻¹ * (Hull.incl (fixed θ)).point m *
        θ.point (torusPoint U c.A a)⁻¹ := by
  rw [u.core_eval sep z f,u.strip_factor sep z]

end FactorUnits

end
end PhaseTwo.Residual

