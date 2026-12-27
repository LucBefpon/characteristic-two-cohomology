import PhaseTwo.ResidualCocharNorm

/-!
# The centralizer factorization on test algebras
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

structure TorusPosition (F : G.Flag) (w : F.P ≃ₗ[ℤ] F.P)
    {s : ℕ} (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (U : N.Torus F.rank)
    (S : N.Torus s) (θ : N.Hom N) : Prop where
  maximal : U.Maximal
  place : ∀ t, S.τ t = U.τ (pullPoints K π t)
  conjugates : ∀ t, θ.point (U.τ t) = U.τ (pullPoints K w.toLinearMap t)

variable [Infinite K]

def torusPoint (U : N.Torus r) (f : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice r)
    (x : Fin s → Rˣ) : N.Point R := U.splitMap.hom R (pushUnits R f x)

theorem torusPoint_natural (U : N.Torus r) (f : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice r)
    (p : R →ₐ[K] R') (x : Fin s → Rˣ) :
    Point.extend p (torusPoint U f x) =
      torusPoint U f (fun i => Units.map p.toRingHom.toMonoidHom (x i)) := by
  rw [torusPoint,torusPoint,U.splitMap.natural,pushUnits_natural]

omit [Infinite K] in
theorem hom_extend (f : N.Hom N) (p : R →ₐ[K] R') (x : N.Point R) :
    Point.extend p (f.point x) = f.point (Point.extend p x) := rfl

namespace CocharacterForm

variable (c : CocharacterForm F w π ρ)

def factor (U : N.Torus F.rank) (θ : N.Hom N)
    (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ)
    (m : (Hull.scheme (fixed θ)).Point R) : N.Point R :=
  torusPoint U c.A a * (Hull.incl (fixed θ)).point m *
    (θ.point (torusPoint U c.A a))⁻¹ * torusPoint U c.B b

theorem factor_natural (U : N.Torus F.rank) (θ : N.Hom N)
    (p : R →ₐ[K] R') (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ)
    (m : (Hull.scheme (fixed θ)).Point R) :
    Point.extend p (c.factor U θ a b m) =
      c.factor U θ (fun i => Units.map p.toRingHom.toMonoidHom (a i))
        (fun i => Units.map p.toRingHom.toMonoidHom (b i)) (Point.extend p m) := by
  rw [factor,factor,map_mul,map_mul,map_mul,map_inv,hom_extend,torusPoint_natural,
    torusPoint_natural]
  rfl

theorem factor_one (U : N.Torus F.rank) (θ : N.Hom N)
    (m : (Hull.scheme (fixed θ)).Point R) :
    c.factor U θ 1 1 m = (Hull.incl (fixed θ)).point m := by
  rw [factor,torusPoint,torusPoint,map_one,map_one,map_one,map_one,map_one,inv_one,
    one_mul,mul_one,mul_one]

end CocharacterForm

end
end PhaseTwo.Residual

