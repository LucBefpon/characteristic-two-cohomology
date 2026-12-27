import PhaseTwo.EtaleNeighborhoodModel
import PhaseTwo.SpectrumProducts

/-! # The simultaneous products of Theorem C by Jacobian presentations on principal opens -/

namespace PhaseTwo.EtaleNeighborhood
open PhaseTwo.Spectrum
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
set_option maxHeartbeats 300000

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
open CharTwo.Extension.TangentAndRees
variable {q : B →ₐ[K] K}


theorem scheme_origin [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {t : C →ₐ[K] K} {l : ℕ} (h : ModelAt q (origin t l)) :
    SchemeModelAt q (origin t l) := by
  let := poly_type K (Fin l) C
  exact scheme_model h.etale

/-- The same residual groups, labels, rank drops and affine dimensions as
in Theorem C, with fppf étale covers on single principal opens of the
targets and the products, for both the marked and normalized points. -/
def InvariantCharts {T : AffineGroup K B} [Algebra.FiniteType K B]
    (redT : T.Reductive) (z : Null T) (k c : GroupCoord red x →ₐ[K] K)
    (Lx : Coord x.property →ₐ[K] K) (r : ℕ) : Prop :=
  SchemeModelAt (groupMark k) (origin (groupMark (groupOne redT z)) r) ∧
  SchemeModelAt (groupMark c) (origin (groupMark (groupOne redT z)) r) ∧
  SchemeModelAt (lieMark red (x := x) Lx) (origin (lieMark redT (x := z) (lieOrigin redT z)) r)

def SchemeProducts (d : F.Data) (x₀ : Null G)
    (c : GroupCoord red x →ₐ[K] K) (Lx : Coord x.property →ₐ[K] K) : Prop :=
    ∃ (n y : G.Point K) (w v : F.P ≃ₗ[ℤ] F.P), IsConj (expPoint red x₀).val n ∧
      OpenAt F n ∧ F.Implements n w.toLinearMap ∧
      IsConj (expPoint red x).val y ∧ OpenAt F y ∧ F.Implements y v.toLinearMap ∧
    ∃ (s : ℕ) (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (hs : Function.Surjective π),
      Anti F w n hs ∧
    ∃ (k : GroupCoord red x →ₐ[K] K), k.comp (groupRestrict red x) = n.eval ∧
    ∃ (θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs))))
      (f : Factors (fixed θ) (inner (subtorus F.T hs)) θ),
      (Hull.incl (transverse (subtorus F.T hs))).comp θ =
        (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs))) ∧
    let T := subtorus F.T hs
    let J := transverse T
    let M := Hull.scheme (fixed θ)
    let e := (Hull.incl J).comp (Hull.incl (fixed θ))
    let redN := central_reductive red d hs
    let sep := Hull.separating J
    let Q := quotientGroup sep f.central
    letI := f.target_finite redN
    let redQ := f.target redN

    let redM := f.source redN
    let α := f.map sep
    let hc : CentralIsogeny α := f.central_isogeny redN
    let U := Hull.torus J F.T (torus_subcentral F.T hs)
    let q := projection sep f.central
    ∃ (D : M.Flag) (dM : D.Data) (ρ : F.P →ₗ[ℤ] D.P)
      (hρ : Function.Surjective ρ), Plus F w n hρ ∧ FixedBase d w e dM ρ ∧
      let V := hc.pushFlag redM redQ D
      ∃ (dQ : V.Data) (j : V.P →ₗ[ℤ] F.P), Projected d w dQ j ∧
        (∀ t, q.point (U.τ t) = V.T.τ (CharTwo.Lattice.pullPoints K j t)) ∧
        V.T.τ.range = U.τ.range.map q.point ∧
        (∀ a, ρ (j a) = hc.characterPull redM redQ D a) ∧
        ∃ (m : M.Point K) (u : D.P ≃ₗ[ℤ] D.P) (u' : V.P ≃ₗ[ℤ] V.P) (z : Null Q),
          Matched d w v n y e α dM dQ ρ j m u u' ∧ (expPoint redQ z).val = α.point m ∧
          SchemeModelAt k (Multiplicity.origin (groupOne redQ z) (p_w d w + r_w w)) ∧
          ssRank dQ < ssRank d ∧
          SchemeModelAt c (origin (groupOne redQ z) (p_w d w + r_w w)) ∧
          SchemeModelAt Lx (origin (lieOrigin redQ z) (p_w d w + r_w w)) ∧
          CentralIsogeny α ∧ ssRank dM < ssRank d ∧
          ∃ zM : Null M, (expPoint redM zM).val = m ∧
            InvariantCharts redM zM k c Lx (p_w d w + r_w w)


end
end PhaseTwo.EtaleNeighborhood
