import PhaseTwo.ManuscriptIntervalFour
import PhaseTwo.CReview

/-! # Corollary 9.4. The four ambient evaluations and the product origins -/

namespace PhaseTwo.ManuscriptInterval
open _root_.PhaseTwo.Slice _root_.PhaseTwo.Spectrum
open _root_.PhaseTwo.Interval CharTwo.Extension.OrbitGeometry
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}


variable {v : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {k : GroupCoord red x →ₐ[K] K}
variable {x₀ : Null G} {c : GroupCoord red x →ₐ[K] K} {y₀ : G.Point K}
    {v₀ : F.P ≃ₗ[ℤ] F.P} {k₀ : GroupCoord red x₀ →ₐ[K] K}
variable {Lx : Coord x.property →ₐ[K] K} {a : F.P} {p : d.RootGroups}
open CharTwo.Lattice
variable {r : ℕ} {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hr : Function.Surjective τ}


open CharTwo.Vertex CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open _root_.PhaseTwo.CReview _root_.PhaseTwo.ManuscriptOrbit.Models
open scoped Classical
universe u
variable {I J : Finset F.P}


structure Marked (k : GroupCoord red x →ₐ[K] K) (Lx : Coord x.property →ₐ[K] K)
    (n : G.Point K) (hi : n^2 = 1) (x₀ : Null G) : Prop where
  involutions : k.comp (groupRes red x) = involutionEval n hi
  nullcone : Lx.comp (quotient x.property) = coneEval x₀.val x₀.property
  tate : (groupMark k).comp (tateRes red x) = tateMark n hi
  ext : (lieMark red Lx).comp (extRes red x) = extMark red x₀
  bar : (lieMark red Lx).comp (cupL red x) = (coneEval x₀.val x₀.property).comp G.evalH

theorem marked (hk : k.comp (groupRestrict red x) = n.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val) (hi : n^2 = 1) :
    Marked k Lx n hi x₀ := by
  have he : Lx.comp (quotient x.property) = coneEval x₀.val x₀.property := by
    apply AlgHom.ext
    intro u
    obtain ⟨t,rfl⟩ := G.polyD.restrict_surjective u
    exact DFunLike.congr_fun hl t
  exact ⟨on_involution hk hi,he,tateRes_mark hk hi,extRes_mark hl,
    AlgHom.ext fun t => DFunLike.congr_fun he (G.evalH t)⟩

theorem marked_origin (red : G.Reductive) (x : Null G) :
    Marked (red := red) (x := x) (groupOne red x) (lieOrigin red x) 1 (one_pow 2)
      ⟨0,G.local_rsq_zero⟩ := by
  let z : Null G := ⟨0,G.local_rsq_zero⟩
  have h : (groupOne red x).comp (groupRestrict red x) = (1 : G.Point K).eval :=
    AlgHom.ext fun a => groupOne_apply red x a
  have h' : (lieOrigin red x).comp (lieRestrict x) = G.model.atVector z.val :=
    AlgHom.ext fun a => lieOrigin_apply red x a
  exact marked (x₀ := z) h h' (one_pow 2)

end
end PhaseTwo.ManuscriptInterval
