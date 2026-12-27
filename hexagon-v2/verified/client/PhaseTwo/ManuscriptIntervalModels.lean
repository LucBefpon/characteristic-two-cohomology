import PhaseTwo.ManuscriptIntervalCharts

/-! # Corollary 9.4. Labelled models at a given open representative -/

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

/-- The ordinary product uses the quotient Q = M′. The invariant product
uses M, retaining both residual labels on the ambient lattice. -/
def Models (i : PairedIndex.{u} red d x I) (t : PairedIndex.{u} red d x₀ J)
    (n : G.Point K) (w : F.P ≃ₗ[ℤ] F.P) : Prop :=
  let h := (reductive_root_hypotheses d red).1
  (∀ a, w a = d.w₀ (w_J h t.stable.1 a)) ∧
  ∃ (hi : n^2 = 1) (k : GroupCoord red x →ₐ[K] K) (Lx : Coord x.property →ₐ[K] K),
    Marked k Lx n hi x₀ ∧
  ∃ (y : G.Point K) (v : F.P ≃ₗ[ℤ] F.P),
    IsConj (expPoint red x).val y ∧ OpenAt F y ∧ F.Implements y v.toLinearMap ∧
    (∀ a, v a = d.w₀ (w_J h i.stable.1 a)) ∧
  ∃ (s : ℕ) (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (hs : Function.Surjective π),
    Anti F w n hs ∧
  ∃ (θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
    (Hull.scheme (transverse (subtorus F.T hs))))
    (f : Factors (fixed θ) (inner (subtorus F.T hs)) θ),
    (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs))) ∧
    let T := subtorus F.T hs
    let N := transverse T
    let M := Hull.scheme (fixed θ)
    let e := (Hull.incl N).comp (Hull.incl (fixed θ))
    let redN := central_reductive red d hs
    let sep := Hull.separating N
    let Q := quotientGroup sep f.central
    letI := f.target_finite redN
    let redQ := f.target redN

    let redM := f.source redN
    let α := f.map sep
    let hc : CentralIsogeny α := f.central_isogeny redN
    let U := Hull.torus N F.T (torus_subcentral F.T hs)
    let q := projection sep f.central
    ∃ (D : M.Flag) (dM : D.Data) (ρ : F.P →ₗ[ℤ] D.P)
      (hρ : Function.Surjective ρ), Plus F w n hρ ∧ FixedBase d w e dM ρ ∧
      let V := hc.pushFlag redM redQ D
      ∃ (dQ : V.Data) (j : V.P →ₗ[ℤ] F.P), Projected d w dQ j ∧
        (∀ t, q.point (U.τ t) = V.T.τ (CharTwo.Lattice.pullPoints K j t)) ∧
        V.T.τ.range = U.τ.range.map q.point ∧
        (∀ a, ρ (j a) = hc.characterPull redM redQ D a) ∧
        ∃ (m : M.Point K) (u : D.P ≃ₗ[ℤ] D.P) (u' : V.P ≃ₗ[ℤ] V.P) (z : Null Q)
          (zM : Null M), Matched d w v n y e α dM dQ ρ j m u u' ∧
          (expPoint redQ z).val = α.point m ∧ (expPoint redM zM).val = m ∧
          (simpleRoots dQ.roots).image j = J ∧ J.image ρ = simpleRoots dM.roots ∧
          (∀ a, (w.symm.trans v) a = w_J h t.stable.1 (w_J h i.stable.1 a)) ∧
          (∀ a, u (ρ a) = ρ (w_J h t.stable.1 (w_J h i.stable.1 a))) ∧
          (∀ a, j (u' a) = w_J h t.stable.1 (w_J h i.stable.1 (j a))) ∧
          Four k Lx redQ z redM zM (p_w d w + r_w w) ∧
          Charts k Lx n hi x₀ redQ z redM zM (p_w d w + r_w w)

end
end PhaseTwo.ManuscriptInterval
