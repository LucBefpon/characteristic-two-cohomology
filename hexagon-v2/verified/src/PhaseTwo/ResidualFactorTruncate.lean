import PhaseTwo.ResidualFactorDirect

/-!
# Removal of the centralizer torus by a regular map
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

theorem Factors.twisted_member (f : Factors H S θ) {x : N.Point K} (hx : x ∈ H)
    (y : N.Point K) : y*x*θ.point y ∈ H := by
  obtain ⟨u,hu,v,hv,hy⟩ := f.product y
  have hc := Subgroup.mem_center_iff.mp (f.central hv) (x*u)
  rw [hy,map_mul,f.fixed u hu,f.inverse v hv]
  suffices u*v*x*(u*v⁻¹) = u*x*u by
    rw [this]
    exact H.mul_mem (H.mul_mem hu hx) hu
  calc
    _ = u * (v * (x*u)) * v⁻¹ := by group
    _ = u*x*u := by rw [← hc]; group

variable [Infinite K] {c : CocharacterForm F w π ρ}

namespace CocharacterForm

def direct (c : CocharacterForm F w π ρ) (U : N.Torus F.rank) (θ : N.Hom N)
    (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ)
    (m : (Hull.scheme (fixed θ)).Point R) : N.Point R :=
  torusPoint U c.A a * (Hull.incl (fixed θ)).point m * torusPoint U c.B b

theorem direct_natural (c : CocharacterForm F w π ρ) (U : N.Torus F.rank)
    (θ : N.Hom N) (p : R →ₐ[K] R') (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ)
    (m : (Hull.scheme (fixed θ)).Point R) :
    Point.extend p (c.direct U θ a b m) =
      c.direct U θ (fun i => Units.map p.toRingHom.toMonoidHom (a i))
        (fun i => Units.map p.toRingHom.toMonoidHom (b i)) (Point.extend p m) := by
  rw [direct,direct,map_mul,map_mul,torusPoint_natural,torusPoint_natural]
  rfl

end CocharacterForm

namespace FactorUnits

variable (u : FactorUnits c (fixed θ) S)

def strip (U : N.Torus F.rank) (x : N.Point R) : N.Point R :=
  (torusPoint U c.A (evalUnits x u.first))⁻¹ * x * (torusPoint U c.B (evalUnits x u.second))⁻¹

theorem strip_natural (U : N.Torus F.rank) (p : R →ₐ[K] R') (x : N.Point R) :
    Point.extend p (u.strip U x) = u.strip U (Point.extend p x) := by
  rw [strip,strip,map_mul,map_mul,map_inv,map_inv,torusPoint_natural,torusPoint_natural]
  rfl

variable (sep : N.separating) (z : TorusPosition F w π U S θ) (f : Factors (fixed θ) S θ)
include u sep z

theorem strip_factor (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ)
    (m : (Hull.scheme (fixed θ)).Point R) :
    u.strip U (c.factor U θ a b m) =
      (torusPoint U c.A a)⁻¹ * (Hull.incl (fixed θ)).point m *
        θ.point (torusPoint U c.A a)⁻¹ := by
  have ha : torusPoint U c.A (a^2) = (torusPoint U c.A a)^2 := by
    rw [torusPoint,torusPoint,map_pow,map_pow]
  rw [strip,(u.recover sep z a b m).1,(u.recover sep z a b m).2,
    CocharacterForm.factor,ha,map_inv]
  group

include f

theorem strip_member (y : N.Point K) : u.strip U y ∈ fixed θ := by
  obtain ⟨⟨a,b,m⟩,he⟩ := c.factor_surjective z f y
  change c.factor U θ a b m = y at he
  rw [← he,u.strip_factor sep z]
  exact f.twisted_member (f.fixed_test m) _

theorem strip_universal : InSubgroup (fixed θ) (u.strip U (⟨AlgHom.id K B⟩ : N.Point B)) := by
  intro g hg
  apply sep
  intro x
  rw [map_zero]
  change (Point.extend x.eval (u.strip U (⟨AlgHom.id K B⟩ : N.Point B))).eval g = 0
  rw [strip_natural]
  exact hg _ (u.strip_member sep z f x)

def core : Hull.Coord (fixed θ) →ₐ[K] B :=
  (Hull.lift (fixed θ) (u.strip_universal sep z f)).eval

theorem core_eval (x : N.Point R) :
    (Hull.incl (fixed θ)).point (⟨x.eval.comp (u.core sep z f)⟩) = u.strip U x := by
  exact u.strip_natural U x.eval (⟨AlgHom.id K B⟩ : N.Point B)

end FactorUnits

end
end PhaseTwo.Residual

