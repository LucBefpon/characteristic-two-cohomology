import PhaseTwo.RepRootPiece
import PhaseTwo.IntervalDimension

/-!
# The single-root Lie product at every singleton-supported residual mark
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
variable {n y : G.Point K} {x : Null G} {red : G.Reductive}
    {v : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {k : GroupCoord red x →ₐ[K] K} {a : F.P} {p : d.RootGroups}
    (g : d.DominantRoot a) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
local notation "wₐ" => reflEquiv d a g.root
local notation "dₐ" => p_w d (reflEquiv d a g.root) + r_w (reflEquiv d a g.root)


def AtRoot (p : d.RootGroups)
    (n y : G.Point K) (v : F.P ≃ₗ[ℤ] F.P) (k : GroupCoord red x →ₐ[K] K)
    (f : Factors (fixed θ) (inner (subtorus F.T hs)) θ) : Prop :=
    let T := subtorus F.T hs
    let J := transverse T
    let N := Hull.scheme J
    let M := Hull.scheme (fixed θ)
    let ι := Hull.incl J
    let e := ι.comp (Hull.incl (fixed θ))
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
    ∀ {D : M.Flag} {dM : D.Data} {ρ : F.P →ₗ[ℤ] D.P}
      {hρ : Function.Surjective ρ}, Plus F wₐ n hρ → FixedBase d wₐ e dM ρ →
      let V := hc.pushFlag redM redQ D
      ∀ {dQ : V.Data} {j : V.P →ₗ[ℤ] F.P},
        (∀ t, q.point (U.τ t) = V.T.τ (CharTwo.Lattice.pullPoints K j t)) →
        ∀ {m : M.Point K} {u : D.P ≃ₗ[ℤ] D.P} {u' : V.P ≃ₗ[ℤ] V.P} {z : Null Q},
          Matched d wₐ v n y e α dM dQ ρ j m u u' → (expPoint redQ z).val = α.point m →
          ModelAt k (origin (groupOne redQ z) dₐ) →
          ∀ Y₀ : N.lie, ι.tangent Y₀ ∈ singlePart d a → N.rsq Y₀ = 0 →
            ∀ {b : Coord z.property →ₐ[K] K} {c : Coord x.property →ₐ[K] K},
              b.comp (lieRestrict z) = Q.model.atVector (q.tangent Y₀) →
              c.comp (lieRestrict x) = G.model.atVector (p.vectors a + ι.tangent Y₀) →
              ∃ φ : Coord x.property →ₐ[K] MvPolynomial (Fin dₐ) (Coord z.property),
                JetAt φ (origin b dₐ) ∧ (origin b dₐ).comp φ = c

include h ht in
theorem root_interval
    (anti : Anti F wₐ n hs)
    (hy : IsConj (expPoint red x).val y) (hy' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap)
    (hθ : (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs))))
    (f : Factors (fixed θ) (inner (subtorus F.T hs)) θ) :
    AtRoot g p n y v k f := by
  unfold AtRoot
  intro T J N M ι e redN sep Q redQ redM α hc U q
  let := f.target_finite redN
  intro D dM ρ hρ p₀ base V dQ j hj m u u' z lab hz hprod Y₀ hs₀ hy₀ b c hb hc'
  have hi : y^2 = 1 := by
    have hh := hy.pow 2
    rwa [(expPoint red x).property,isConj_one_right] at hh
  obtain ⟨r,τ,hτ,p'⟩ := plus_exists hv hi
  obtain ⟨Y,hY,hY',hY''⟩ := supported_lift (z := z) (redQ := redQ) red p' lab.projection
    (by rw [hz]; exact lab.quotient) (null_lift sep f.central) (fun _ => rfl) hj
  obtain ⟨P,hP⟩ := lie_projection_of_inner T sep
  exact root_partition_product g h ht red hs P hτ ι q (Hull.incl (fixed θ)) anti p₀ p'
    (fixed_embedding hθ) base redM redQ dQ lab (hc.pushFlag_plus redM redQ D)
    hz hy hy' hv (Hull.tangent J) hP hY hY' hY'' (lie_product_dimension d dQ hprod).le
    Y₀ hs₀ hy₀ hb hc'


end PhaseTwo.Rep
