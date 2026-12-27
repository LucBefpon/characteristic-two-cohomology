import PhaseTwo.ToralAway

/-! # The relative degree bound for the actual immersion -/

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

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
open PhaseTwo.Chart PhaseTwo.Multiplicity PhaseTwo.Interval



theorem comparison_degree (red : G.Reductive) (redN : N.Reductive)
    (d : F.Data) (dM : D.Data)
    {hρ : Function.Surjective ρ} (h : Anti F w n hs) (p : Plus F w n hρ)
    (c : CocharacterForm F w π ρ) (tp : TorusPosition F w π U S θ) (fac : Factors (fixed θ) S θ)
    (hj : ∀ t, j.point (U.τ t) = F.T.τ t) (hθ : j.comp θ = (AffineGroup.conjugate n).comp j)
    (hp : Relative F D π ρ v u (j.comp (Hull.incl (fixed θ))) n m)
    {redM : (Hull.scheme (fixed θ)).Reductive} {zM : Null (Hull.scheme (fixed θ))}
    (hm : (expPoint redM zM).val = m)
    [Finite ι] {a : Frame S} {ψ : N.rightInvariants S.τ.range →ₐ[K] C}
    {l : Coordinates a ψ ι} [IsDomain (Piece a ψ ι)]
    {t : OpenProduct ι (a_w w) (s - a_w w) (GroupCoord redM zM)}
    [IsDomain (Localization.Away t)]
    {f : Piece a ψ ι →ₐ[K] Localization.Away t} (hf : Function.Injective f)
    (he : f.comp l.immersion = (loc K t).comp
      (parcel (c.chartValue U θ (groupProjection redM zM) ι)
        (OpenProduct.outer K ι _ _ _) (OpenProduct.outer K ι _ _ _))) :
    CharTwo.Degree.degree f.toRingHom hf * 2 ^ a_w v ≤ 2 ^ (a_w w + a_w u) := by
  let := group_domain redM zM
  let := group_finite redM zM
  apply substitution_degree_away red redN d dM h p tp fac hj hθ hp (orbit_ring redM zM hm) c f hf
  rintro _ ⟨y,rfl⟩
  obtain ⟨g,hg⟩ := diagonal_poly (c.chartValue U θ (groupProjection redM zM) ι)
    (OpenProduct.outer K ι _ _ _) ⟨y,rfl⟩
  exact ⟨l.immersion g,(DFunLike.congr_fun he g).trans (congrArg (loc K _) hg)⟩

end
end PhaseTwo.Toral
