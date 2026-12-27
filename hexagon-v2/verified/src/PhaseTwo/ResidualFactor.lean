import PhaseTwo.ResidualFactorEquiv

/-!
# The factorization is a change of coordinates followed by torus squaring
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

variable [Infinite K] {c : CocharacterForm F w π ρ}
    (u : FactorUnits c (fixed θ) S) (sep : N.separating)
    (z : TorusPosition F w π U S θ) (f : Factors (fixed θ) S θ)

def adjust (a : Fin (a_w w) → Rˣ) (m : (Hull.scheme (fixed θ)).Point R) :
    (Hull.scheme (fixed θ)).Point R :=
  ⟨(c.factor U θ a 1 m).eval.comp (u.core sep z f)⟩

theorem incl_adjust (a : Fin (a_w w) → Rˣ) (m : (Hull.scheme (fixed θ)).Point R) :
    (Hull.incl (fixed θ)).point (u.adjust sep z f a m) =
    (torusPoint U c.A a)⁻¹ * (Hull.incl (fixed θ)).point m * θ.point (torusPoint U c.A a)⁻¹ :=
  u.twisted_core sep z f a 1 m

theorem adjust_inverse (a : Fin (a_w w) → Rˣ) (m : (Hull.scheme (fixed θ)).Point R) :
    u.adjust sep z f a⁻¹ (u.adjust sep z f a m) = m := by
  apply Hull.point_inj (fixed θ)
  have hi : torusPoint U c.A a⁻¹ = (torusPoint U c.A a)⁻¹ := by
    rw [torusPoint,torusPoint,map_inv,map_inv]
  rw [incl_adjust,incl_adjust,hi,inv_inv,map_inv]
  group

theorem adjust_natural (p : R →ₐ[K] R') (a : Fin (a_w w) → Rˣ)
    (m : (Hull.scheme (fixed θ)).Point R) :
    Point.extend p (u.adjust sep z f a m) =
      u.adjust sep z f (fun i => Units.map p.toRingHom.toMonoidHom (a i)) (Point.extend p m) := by
  have he := c.factor_natural U θ p a 1 m
  have hu : (fun i : Fin (s-a_w w) => Units.map p.toRingHom.toMonoidHom ((1 : Fin (s-a_w w) → Rˣ) i))
      = 1 := funext fun _ => map_one _
  rw [hu] at he
  exact congrArg (fun x : N.Point R' => (⟨x.eval.comp (u.core sep z f)⟩ :
    (Hull.scheme (fixed θ)).Point R')) he

theorem factor_direct (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ)
    (m : (Hull.scheme (fixed θ)).Point R) :
    c.factor U θ a b m = c.direct U θ (a^2) b (u.adjust sep z f a m) := by
  have ha : torusPoint U c.A (a^2) = (torusPoint U c.A a)^2 := by
    rw [torusPoint,torusPoint,map_pow,map_pow]
  rw [CocharacterForm.direct,incl_adjust,CocharacterForm.factor,ha,map_inv]
  group

end FactorUnits

end
end PhaseTwo.Residual

