import PhaseTwo.ManuscriptIntervalLieMark

/-! # Corollary 9.4. The compatible ambient Lie map for the first root -/

namespace PhaseTwo.ManuscriptInterval
open _root_.PhaseTwo.Slice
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

theorem root_pair_square
    (g : d.DominantRoot a) (l : First d v₀ a) (hp : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hw : w = reflEquiv d a g.root)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val)
    (h : Anti F w n hs) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1)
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
              (expPoint redQ z₀).val.eval ∧ ModelAt c (origin b (p_w d w + r_w w)) ∧
              ∃ Lz : Coord z.property →ₐ[K] K, Lz.comp (lieRestrict z) =
                Q.model.atVector z₀.val ∧ LieSquare x z Lx Lz (p_w d w + r_w w) := by
  subst w
  intro T J M e redN sep Q redQ redM α hc U q
  let := f.target_finite redN
  obtain ⟨D,dM,ρ,hρ,p₀,base,dQ,j,pr,hj,hj',hρj,m,u,u',z,lab,hz,hprod,
      m₀,u₀,u₀',z₀,lab₀,hz₀,b,hb,hb'⟩ :=
    group_pair d h hn hi (dominant_signs g) hy hy' hv hk h₀ hy₀ hy₀' hv₀ hk₀ hθ f
  let V := hc.pushFlag redM redQ D
  obtain ⟨P,hP⟩ := lie_projection_of_inner T sep
  have H := aligned (fun _ => rfl) hj hj' hP
  have hz₀' : V.Implements (expPoint redQ z₀).val u₀'.toLinearMap := by
    rw [hz₀]
    exact lab₀.quotient
  obtain ⟨Y,hY,hY',hx,hu⟩ := split_marked red redQ l g hp h H pr lab₀.projection hy₀ hv₀ hz₀'
  rw [hP] at hu
  obtain ⟨Lz,hl'⟩ := (mem_closure _ _).mp ((paired_incidence redQ z z₀).mp ⟨b,hb⟩)
  refine ⟨D,dM,ρ,hρ,p₀,base,dQ,j,pr,hj,hj',hρj,m,u,u',z,lab,hz,hprod,
    m₀,u₀,u₀',z₀,lab₀,hz₀,b,hb,hb',Lz,hl',lie_product_square red redQ hl hl' hx hu ?_⟩
  have hr : AtRootSquare g p n y v k f := root_interval_square (k := k) g hp ht h hy hy' hv hθ f
  unfold AtRootSquare at hr
  intro b' c' hb'' hc'
  exact hr p₀ base hj lab hz hprod Y hY hY' hb'' hc'


end
end PhaseTwo.ManuscriptInterval
