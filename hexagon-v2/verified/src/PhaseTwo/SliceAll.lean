import PhaseTwo.SliceDirect

/-!
# Theorem C, local models of paired orbit closures

The simultaneous models use the direct central quotient. All the
intermediate choices, the root maps, the two residual labels, the
central isogeny and the strict rank decrease are conclusions.
-/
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

theorem all_models (d : F.Data)
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val)
    (hne : (expPoint red x₀).val ≠ 1) :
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
          ModelAt k (Multiplicity.origin (groupOne redQ z) (p_w d w + r_w w)) ∧
          ssRank dQ < ssRank d ∧
          ModelAt c (origin (groupOne redQ z) (p_w d w + r_w w)) ∧
          ModelAt Lx (origin (lieOrigin redQ z) (p_w d w + r_w w)) := by
  obtain ⟨n,hn,hi,ho,w,hw,_⟩ := exists_open_normalizer red d _ (expPoint red x₀).property
  obtain ⟨y,hy,_,hy',v,hv,_⟩ := exists_open_normalizer red d _ (expPoint red x).property
  obtain ⟨s,π,hs,h⟩ := anti_exists hw hi
  have hm : On red x n := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp hn
    exact On.conj ⟨c,h₀⟩ g
  obtain ⟨k,hk⟩ := hm
  obtain ⟨_,_,_,θ,hθ,f⟩ := h.realize red d hw ((invol_iff _).mpr hi)
  exact ⟨n,y,w,v,hn,ho,hw,hy,hy',hv,s,π,hs,h,k,hk,θ,f,hθ,
    direct_pair d h h₀ hl hy hy' hv hn ho hw hne hk hθ f⟩


end
end PhaseTwo.Slice
