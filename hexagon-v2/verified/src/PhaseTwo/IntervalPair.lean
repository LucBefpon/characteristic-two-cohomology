import PhaseTwo.IntervalMoved

/-! # Both labels in one quotient with the marked group product -/
namespace PhaseTwo.Interval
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

theorem group_pair (d : F.Data)
    (h : Anti F w n hs) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (hsg : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    (hy : IsConj (expPoint red x).val y) (hy' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap) (hk : k.comp (groupRestrict red x) = n.eval)
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hy₀ : IsConj (expPoint red x₀).val y₀) (hy₀' : OpenAt F y₀)
    (hv₀ : F.Implements y₀ v₀.toLinearMap) (hk₀ : k₀.comp (groupRestrict red x₀) = n.eval)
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
          ∃ (m₀ : M.Point K) (u₀ : D.P ≃ₗ[ℤ] D.P) (u₀' : V.P ≃ₗ[ℤ] V.P) (z₀ : Null Q),
            Matched d w v₀ n y₀ e α dM dQ ρ j m₀ u₀ u₀' ∧
            (expPoint redQ z₀).val = α.point m₀ ∧
            ∃ b : GroupCoord redQ z →ₐ[K] K, b.comp (groupRestrict redQ z) =
              (expPoint redQ z₀).val.eval ∧ ModelAt c (origin b (p_w d w + r_w w)) := by
  intro T J M e redN sep Q redQ redM α hc U q
  let := f.target_finite redN
  obtain ⟨D,dM,ρ,hρ,p,b,dQ,j,pr,hj,hj',hρj,m,u,u',z,lab,hz,hprod⟩ :=
    group_interval d h hn hi hsg hy hy' hv hk hθ f
  let V := hc.pushFlag redM redQ D
  have he := fixed_embedding hθ
  have hp := placed red redM hn h p he b
  obtain ⟨m₀,u₀,l₀⟩ := (normalizer_interval d h hn hi hsg hy₀ hy₀' hv₀ hk₀ hθ f dM hp).1
  have tr := transfer sep f
  have r := Residual.transfer redM redQ hc tr.pts hρj
  obtain ⟨u₀',hl₀⟩ := l₀.matching red h p he b pr r hp hy₀' hv₀ hn hi
    (hc.pushFlag_plus redM redQ D) tr
  have hm : (α.point m₀)^2 = 1 := by rw [← map_pow,(invol_iff _).mpr l₀.inv,map_one]
  obtain ⟨z₀,hz₀⟩ := (expEquiv redQ).surjective ⟨_,hm⟩
  have hz₀' : (expPoint redQ z₀).val = α.point m₀ := congrArg Subtype.val hz₀
  exact ⟨D,dM,ρ,hρ,p,b,dQ,j,pr,hj,hj',hρj,m,u,u',z,lab,hz,hprod,m₀,u₀,u₀',z₀,hl₀,hz₀',
    normalizer_moved d h hn hi hsg hy hy' hv hk h₀ hθ f dM hp m u lab.label z hz m₀
      (hy₀.trans l₀.upper.conj) z₀ hz₀'⟩


end
end PhaseTwo.Interval
