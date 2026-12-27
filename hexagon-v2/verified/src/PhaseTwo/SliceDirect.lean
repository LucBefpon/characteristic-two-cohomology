import PhaseTwo.SliceInduction
import PhaseTwo.RepTowerTransport

/-! # Both models for the single quotient determined by the marked orbit -/
namespace PhaseTwo.Slice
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

section
variable [Algebra.FiniteType K ((Hull.scheme (transverse (subtorus F.T hs))).rightInvariants
      (inner (subtorus F.T hs)).τ.range)]
    {V : (residual (subtorus F.T hs)).Flag}
    {redQ : (residual (subtorus F.T hs)).Reductive}
    {z : Null (residual (subtorus F.T hs))}
    {j : V.P →ₗ[ℤ] F.P} {u : V.P ≃ₗ[ℤ] V.P}

theorem Paired.direct (h : Paired d w v hs c Lx) (a : Anti F w n hs)
    (hz : V.Implements (expPoint redQ z).val u.toLinearMap)
    (hp : ∀ t, j (u t) = v (j t))
    (hj : ∀ t, (residualMap (subtorus F.T hs)).point
      ((Hull.torus _ F.T (torus_subcentral F.T hs)).τ t) = V.T.τ (pullPoints K j t)) :
    ModelAt c (origin (groupOne redQ z) (p_w d w + r_w w)) ∧
    ModelAt Lx (origin (lieOrigin redQ z) (p_w d w + r_w w)) := by
  obtain ⟨C,_,_,_,Q,redf,W,df,jf,uf,zf,pr,hzf,_,hpf,⟨i,hi⟩,hg,hl⟩ := h
  obtain ⟨eL,eG⟩ := residual_transport redQ redf a pr hz hzf hp hpf hj i hi
  exact ⟨transport_model eG hg,transport_model eL hl⟩

end

theorem direct_pair (d : F.Data) (h : Anti F w n hs)
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val)
    (hy : IsConj (expPoint red x).val y) (hy' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap)
    (hy₀ : IsConj (expPoint red x₀).val n) (hy₀' : OpenAt F n)
    (hv₀ : F.Implements n w.toLinearMap) (hne : (expPoint red x₀).val ≠ 1)
    (hk : k.comp (groupRestrict red x) = n.eval)
    (hθ : (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs))))
    (f : Factors (fixed θ) (inner (subtorus F.T hs)) θ) :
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
          ModelAt k (Multiplicity.origin (groupOne redQ z) (p_w d w + r_w w)) ∧
          ssRank dQ < ssRank d ∧
          ModelAt c (origin (groupOne redQ z) (p_w d w + r_w w)) ∧
          ModelAt Lx (origin (lieOrigin redQ z) (p_w d w + r_w w)) := by
  intro T J M e redN sep Q redQ redM α hc U q
  let := f.target_finite redN
  have hi := (On.orbit hy₀).square
  have hn : n ≠ 1 := by
    intro hn
    obtain ⟨g,hg⟩ := isConj_iff.mp hy₀.symm
    rw [hn,mul_one,mul_inv_cancel] at hg
    exact hne hg.symm
  have hsg := (open_label red d hi hv₀ (open_cell_self hy₀')).2.2
  obtain ⟨D,dM,ρ,hρ,p,b,dQ,j,pr,hj,hj',hρj,m,u,u',z,lab,hz,hprod⟩ :=
    group_interval d h hv₀ hi hsg hy hy' hv hk hθ f
  have ha := paired_models d h h₀ hl hy hy' hv hy₀ hy₀' hv₀ hne
  let V := hc.pushFlag redM redQ D
  have hvz : V.Implements (expPoint redQ z).val u'.toLinearMap := by
    rw [hz]
    exact lab.quotient
  exact ⟨D,dM,ρ,hρ,p,b,dQ,j,pr,hj,hj',hρj,m,u,u',z,lab,hz,hprod,lab.smaller hn,
    ha.direct h hvz lab.projection hj⟩


end
end PhaseTwo.Slice
