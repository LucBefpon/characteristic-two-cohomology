import PhaseTwo.ToralDegree
import PhaseTwo.IntervalGraph
import PhaseTwo.ResidualFactorPoints

/-! # The preimage of a residual orbit closure under the torus factorization -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {N : AffineGroup K B} {ι : Type}
variable {F : G.Flag} {w : F.P ≃ₗ[ℤ] F.P} {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r} {U : N.Torus F.rank} {S : N.Torus s} {θ : N.Hom N}
    {c : CocharacterForm F w π ρ}


section
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {α : G.Hom N} {red : G.Reductive} {redN : N.Reductive} {x : Null G} {z : Null N}

theorem image_iff (h : Transfer α) (he : (expPoint redN z).val = α.point (expPoint red x).val)
    (m : G.Point K) : On redN z (α.point m) ↔ On red x m := by
  rw [on_iff,on_iff]
  constructor
  · intro hm g hg
    obtain ⟨b,hb⟩ := h.squares g
    change α.pull b = g^2 at hb
    have hv : groupRestrict redN z b = 0 := by
      rw [group_zero]
      intro y
      obtain ⟨t,rfl⟩ := h.pts.surjective y
      rw [he,← map_mul,← map_inv,← map_mul,Hom.point_eval,hb,map_pow,(group_zero red x g).mp hg t,
        zero_pow (by decide : 2 ≠ 0)]
    have h₀ := hm b hv
    rw [Hom.point_eval,hb,map_pow] at h₀
    exact IsNilpotent.eq_zero ⟨2,h₀⟩
  intro hm g hg
  rw [Hom.point_eval]
  apply hm
  rw [group_zero]
  intro t
  rw [← Hom.point_eval,map_mul,map_mul,map_inv,← he]
  exact (group_zero redN z g).mp hg _

theorem on_conj_iff (m g : G.Point K) : On red x (g*m*g⁻¹) ↔ On red x m := by
  constructor
  · intro h
    convert h.conj g⁻¹ using 1
    group
  exact fun h => h.conj g
end

variable [Infinite K]

theorem factor_projection (c : CocharacterForm F w π ρ)
    (sep : N.separating) (tp : TorusPosition F w π U S θ) (fac : Factors (fixed θ) S θ)
    (a : Fin (a_w w) → Kˣ) (b : Fin (s-a_w w) → Kˣ) (m : (Hull.scheme (fixed θ)).Point K) :
    let q := projection sep fac.central
    q.point (c.factor U θ a b m) =
      q.point (torusPoint U c.A a) * (fac.map sep).point m * (q.point (torusPoint U c.A a))⁻¹ := by
  intro q
  let t := torusPoint U c.A a
  let y := (Hull.incl (fixed θ)).point m
  have h₁ : q.point (t * (θ.point t)⁻¹ * torusPoint U c.B b) = 1 :=
    (fibre sep fac.central _).mpr ⟨_,(tp.factor_torus c a b).symm⟩
  have h₂ : c.factor U θ a b m = t*y*t⁻¹ * (t * (θ.point t)⁻¹ * torusPoint U c.B b) := by
    change t*y*(θ.point t)⁻¹*torusPoint U c.B b = _
    group
  rw [h₂,map_mul,h₁,mul_one,map_mul,map_mul,map_inv]
  rfl

end
end PhaseTwo.Toral
