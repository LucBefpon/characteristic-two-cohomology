import PhaseTwo.ToralRatio
import PhaseTwo.ToralGeneration

/-! # Removing the fixed torus coordinates before restricting minors -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K]
  [CommRing A] [Algebra K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Rigidity PhaseTwo.Residual
variable {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {hs : Function.Surjective π} 
open CharTwo.OrbitLattice Module
variable {B : Type} [CommRing B] [Algebra K B] {N : AffineGroup K B}
    {U : N.Torus F.rank} {S : N.Torus s} {θ : N.Hom N} {j : N.Hom G}
    {D : (Hull.scheme (fixed θ)).Flag} {dM : D.Data} {m : (Hull.scheme (fixed θ)).Point K}
    {u : D.P ≃ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P} {ρ : F.P →ₗ[ℤ] D.P}
    {c : CocharacterForm F w π ρ}
    {C ι : Type} [CommRing C] [Algebra K C] {q : Hull.Coord (fixed θ) →ₐ[K] C}
open PhaseTwo.Residual.OpenProduct CharTwo.Degree

variable [Infinite K]


def stripPull (j : N.Hom G) (U : N.Torus F.rank)
    (d' : FactorUnits c (fixed θ) S) (m : (Hull.scheme (fixed θ)).Point K) (f : A) : B :=
  (j.point (N.generic * (torusPoint U c.B d'.second)⁻¹) *
    CharTwo.AffineGroup.base B ((j.comp (Hull.incl (fixed θ))).point m)⁻¹).eval f

theorem stripPull_at (d' : FactorUnits c (fixed θ) S)
    (sep : N.separating) (z : TorusPosition F w π U S θ)
    (hj : ∀ t, j.point (U.τ t) = F.T.τ t) (hθ : j.comp θ = (AffineGroup.conjugate n).comp j)
    (m x : (Hull.scheme (fixed θ)).Point K)
    (a : Fin (a_w w) → Kˣ) (b : Fin (s-a_w w) → Kˣ) (f : A) :
    (c.factor U θ a b x).eval (stripPull j U d' m f) =
      (slice F (j.comp (Hull.incl (fixed θ))) n m x (pushUnits K c.A a)).eval f := by
  let y := c.factor U θ a b x
  have h₂ : (fun i => Units.map y.eval.toRingHom.toMonoidHom (d'.second i)) = b :=
    (d'.recover sep z a b x).2
  have hc : j.point (θ.point (torusPoint U c.A a)) =
      n⁻¹ * j.point (torusPoint U c.A a) * n :=
    (congrArg (fun k : N.Hom G => k.point (torusPoint U c.A a)) hθ).trans (conjugate_at n (j.point (torusPoint U c.A a)))
  have he (z' : N.Point B) : Point.extend y.eval (j.point z') = j.point (Point.extend y.eval z') := rfl
  change y.eval _ = _
  rw [stripPull,← Point.extend_eval,map_mul,he,extend_base,map_mul,map_inv,
    torusPoint_natural,h₂,show Point.extend y.eval N.generic = y from rfl]
  unfold y CocharacterForm.factor
  rw [mul_inv_cancel_right,map_mul,map_mul,map_inv,hc,torusPoint,U.splitMap_ground,hj]
  rfl

theorem stripped_chart (d' : FactorUnits c (fixed θ) S)
    (sep : N.separating) (z : TorusPosition F w π U S θ)
    (hj : ∀ t, j.point (U.τ t) = F.T.τ t) (hθ : j.comp θ = (AffineGroup.conjugate n).comp j)
    (m : (Hull.scheme (fixed θ)).Point K) (q : Hull.Coord (fixed θ) →ₐ[K] C)
    (p : OpenProduct ι (a_w w) (s-a_w w) C →ₐ[K] K) (f : A) :
    p (c.substitution U θ q ι (MvPolynomial.C (stripPull j U d' m f))) =
      (slice F (j.comp (Hull.incl (fixed θ))) n m
        ⟨(p.comp (OpenProduct.base K ι _ _ C)).comp q⟩
        (pushUnits K c.A (fun i => Units.map p.toRingHom.toMonoidHom (ta K ι _ _ C i)))).eval f := by
  rw [c.substitution_C,← Point.extend_eval,CocharacterForm.chartValue,
    CocharacterForm.factor_natural,stripPull_at d' sep z hj hθ]
  rfl

end
end PhaseTwo.Toral
