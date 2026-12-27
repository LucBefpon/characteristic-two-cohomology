import PhaseTwo.ResidualRootSplit

/-!
# Integral coordinates for the two residual tori

A cocharacter basis consists of the fixed summand, lifts A of the
interchange summands, and the remaining inverted summands. In the
inverted lattice the first coordinates are the differences of A.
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

structure CocharacterForm (F : G.Flag) (w : F.P ≃ₗ[ℤ] F.P)
    {s r : ℕ} (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (ρ : F.P →ₗ[ℤ] CharTwo.Lattice r) where
  split : CharTwo.Lattice s ≃ₗ[ℤ]
    CharTwo.Lattice (a_w w) × CharTwo.Lattice (s-a_w w)
  A : CharTwo.Lattice (a_w w) →ₗ[ℤ] F.Y
  P : CharTwo.Lattice (a_w w) →ₗ[ℤ] CharTwo.Lattice r
  first : ∀ a, A a - dualMap w.toLinearMap (A a) = dualMap π (split.symm (a,0))
  twice : ∀ a, A a + A a = dualMap ρ (P a) + dualMap π (split.symm (a,0))
  equiv : (CharTwo.Lattice r × CharTwo.Lattice (a_w w) × CharTwo.Lattice (s-a_w w))
    ≃ₗ[ℤ] F.Y
  equiv_apply : ∀ x a b, equiv (x,a,b) = dualMap ρ x + A a + dualMap π (split.symm (0,b))

end
end PhaseTwo.Residual

