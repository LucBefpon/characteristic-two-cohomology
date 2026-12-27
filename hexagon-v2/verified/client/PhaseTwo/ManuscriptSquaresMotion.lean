import PhaseTwo.ManuscriptOrbitCover

/-!
# Transport smoothness of the scheme stabilizer along the orbit
-/
namespace PhaseTwo.ManuscriptSquares
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

theorem lift_points {U : G.SubgroupEquations} (hu : U.scheme.Smooth) (p : R →ₐ[K] S)
    (hp : Function.Surjective p) (hn : ∀ a b, p a = 0 → p b = 0 → a*b = 0)
    (z : G.Point S) (hz : z ∈ U.points S) : ∃ w ∈ U.points R, Point.extend p w = z := by
  rw [← U.range] at hz
  obtain ⟨u,rfl⟩ := hz
  obtain ⟨v,hv⟩ := hu p hp hn u.eval
  let w : U.scheme.Point R := ⟨v⟩
  refine ⟨U.incl.point w,by rw [← U.range]; exact ⟨w,rfl⟩,?_⟩
  exact congrArg U.incl.point (show Point.extend p w = u from Point.ext hv)

theorem conjugate (X : G.AlgebraAction B) (x : B →ₐ[K] K) (g : G.Point K) (z : G.Point R) :
    base R g * z * (base R g)⁻¹ ∈ (X.schemeStabilizer (move X x g)).points R ↔
      z ∈ (X.schemeStabilizer x).points R := by
  let p := (Algebra.ofId K R).comp x
  let q := (Algebra.ofId K R).comp (move X x g)
  have he : q = X.point p (base R g)⁻¹ := by
    dsimp only [q,p]
    rw [← base_inv,point_at]
    exact congrArg (Algebra.ofId K R).comp (AlgHom.ext (X.orbitAt_eval x g))
  change X.point q (base R g * z * (base R g)⁻¹)⁻¹ = q ↔ X.point p z⁻¹ = p
  rw [he,mul_inv_rev,mul_inv_rev,inv_inv,← point_mul,inv_mul_cancel_left,point_mul]
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have hh := congrArg (X.point · (base R g)) h
  rwa [← point_mul,inv_mul_cancel,point_one,← X.point_mul p (base R g)⁻¹,inv_mul_cancel,point_one] at hh

theorem smooth (X : G.AlgebraAction B) (x : B →ₐ[K] K) (g : G.Point K)
    (h : (X.schemeStabilizer (move X x g)).scheme.Smooth) :
    (X.schemeStabilizer x).scheme.Smooth := by
  apply SubgroupEquations.smooth_of_lifts
  intro R S _ _ _ _ p hp hn z hz
  obtain ⟨w,hw,he⟩ := lift_points h p hp hn _ ((conjugate X x g z).mpr hz)
  refine ⟨(base R g)⁻¹ * w * base R g,(conjugate X x g _).mp ?_,?_⟩
  · rw [← mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]
    exact hw
  rw [map_mul,map_mul,map_inv,extend_base,he,← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]

end
end PhaseTwo.ManuscriptSquares
