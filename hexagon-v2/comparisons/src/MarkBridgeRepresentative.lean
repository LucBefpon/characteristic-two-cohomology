import MarkBridgeCharts
import PhaseTwo.ManuscriptInterval

/-!
# From the labelled interval to the product witnesses in Theorem C

The interval result supplies the actual transverse groups, isogeny and
matched residual labels. Both group markings use those same data, and
the two Lie comparisons are shared literally.
-/
namespace MarkBridge
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.OrbitGeometry CharTwo.ExtensionA204.IntegrationDischarge
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Interval PhaseTwo.Slice PhaseTwo.Rep
open PhaseTwo.Residual PhaseTwo.Chart PhaseTwo.Spectrum PhaseTwo.EtaleNeighborhood
open PhaseTwo.CReview PhaseTwo.ManuscriptInterval
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {red : G.Reductive} {x x₀ : Null G} {F : G.Flag} {d : F.Data}
    {c : GroupCoord red x →ₐ[K] K} {l : Coord x.property →ₐ[K] K}
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}

/-- Keep the witnesses needed to project to SchemeProducts without
rechoosing the transverse data or any chart. The input n can be the vertex
for the interval theorem. The strict rank conclusion is then conditional. -/
def AtRepresentative (d : F.Data) (x₀ : Null G)
    (c : GroupCoord red x →ₐ[K] K) (l : Coord x.property →ₐ[K] K)
    (n : G.Point K) (w : F.P ≃ₗ[ℤ] F.P) : Prop :=
  IsConj (expPoint red x₀).val n ∧ OpenAt F n ∧ F.Implements n w.toLinearMap ∧
  ∃ (hi : n^2 = 1) (k : GroupCoord red x →ₐ[K] K) (y : G.Point K) (v : F.P ≃ₗ[ℤ] F.P),
    k.comp (groupRestrict red x) = n.eval ∧
    IsConj (expPoint red x).val y ∧ OpenAt F y ∧ F.Implements y v.toLinearMap ∧
  ∃ (s : ℕ) (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (hs : Function.Surjective π),
    Anti F w n hs ∧
  ∃ (θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs))))
    (f : Factors (PhaseTwo.Residual.fixed θ) (inner (subtorus F.T hs)) θ),
    (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs))) ∧
    let T := subtorus F.T hs
    let N := transverse T
    let M := Hull.scheme (PhaseTwo.Residual.fixed θ)
    let e := (Hull.incl N).comp (Hull.incl (PhaseTwo.Residual.fixed θ))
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
    ∃ (D : M.Flag) (dM : D.Data) (ρ : F.P →ₗ[ℤ] D.P) (hρ : Function.Surjective ρ),
      Plus F w n hρ ∧ FixedBase d w e dM ρ ∧
      let V := hc.pushFlag redM redQ D
      ∃ (dQ : V.Data) (j : V.P →ₗ[ℤ] F.P), Projected d w dQ j ∧
        (∀ t, q.point (U.τ t) = V.T.τ (CharTwo.Lattice.pullPoints K j t)) ∧
        V.T.τ.range = U.τ.range.map q.point ∧
        (∀ a, ρ (j a) = hc.characterPull redM redQ D a) ∧
        ∃ (m : M.Point K) (u : D.P ≃ₗ[ℤ] D.P) (u' : V.P ≃ₗ[ℤ] V.P) (z : Null Q) (zM : Null M),
          Matched d w v n y e α dM dQ ρ j m u u' ∧
          (expPoint redQ z).val = α.point m ∧ (expPoint redM zM).val = m ∧
          (n ≠ 1 → ssRank dM < ssRank d ∧ ssRank dQ < ssRank d) ∧
          let r := p_w d w + r_w w
          ∃ (N₀ : FourComparisons k l n hi x₀ redQ z redM zM r)
            (L : FourComparisons c l (expPoint red x₀).val (expPoint red x₀).property
              x₀ redQ z redM zM r), N₀.nullcone = L.nullcone ∧ N₀.ext = L.ext

universe u
variable {I J : Finset F.P}

/-- The actual Models witness, including the Charts at its tail, supplies
the comparisons for that witness. Surjectivity pins down the given Lie mark. -/
theorem of_models {i : PairedIndex.{u} red d x I} {t : PairedIndex.{u} red d x₀ J}
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : l.comp (lieRestrict x) = G.model.atVector x₀.val)
    (hn : IsConj (expPoint red x₀).val n) (ho : OpenAt F n) (hw : F.Implements n w.toLinearMap)
    (h : Models i t n w) : AtRepresentative d x₀ c l n w := by
  obtain ⟨_, hi, k, l', marks, y, v, hy, ho', hv, _, s, π, hs, anti, θ, f, hθ, D, dM, ρ, hρ,
    plus, base, dQ, j, pr, hj, hj', hρj, m, a, b, z, zM, lab, hz, hm, _, _, _, _, _, four, ch⟩ := h
  have hk : k.comp (groupRestrict red x) = n.eval := by
    rw [groupRestrict, ← AlgHom.comp_assoc, marks.involutions]
    exact AlgHom.ext (involutionEval_restrict n hi)
  have eq : l' = l := cancel_quotient (quotient_surjective x.property)
    (marks.nullcone.trans (marked h₀ hl (expPoint red x₀).property).nullcone.symm)
  subst l'
  let redN := central_reductive red d hs
  let := f.target_finite redN
  obtain ⟨N⟩ := charts ch
  have orig := at_original h₀ hk hn four
  obtain ⟨L⟩ := charts (orig.charts (marked h₀ hl (expPoint red x₀).property))
  exact ⟨hn, ho, hw, hi, k, y, v, hk, hy, ho', hv, s, π, hs, anti, θ, f, hθ, D, dM, ρ, hρ,
    plus, base, dQ, j, pr, hj, hj', hρj, m, a, b, z, zM, lab, hz, hm,
    fun hne => ⟨lab.rank.trans_lt (lab.smaller hne), lab.smaller hne⟩,
    N, ⟨L.involutions, N.nullcone, L.tate, N.ext⟩, rfl, rfl⟩

/-- Any specified open representative works, also in the interval's
vertex case. The closure labels and their inclusion are recovered. -/
theorem interval (d : F.Data)
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : l.comp (lieRestrict x) = G.model.atVector x₀.val)
    (hn : IsConj (expPoint red x₀).val n) (ho : OpenAt F n) (hw : F.Implements n w.toLinearMap) :
    AtRepresentative d x₀ c l n w := by
  obtain ⟨I, i, _⟩ := index_unique.{0} red d x
  obtain ⟨J, t, _⟩ := index_unique.{0} red d x₀
  have hIJ := (interval_order i.stable t.stable i.lie t.lie).2.mp
    ((on_group_ideal red x x₀).mp ⟨c, h₀⟩)
  exact of_models h₀ hl hn ho hw (corollary_9_4 i t hIJ hn ho hw)

/-- Projection to the release's six principal-open products using the
closed rows of these comparisons and their original chart maps. -/
theorem AtRepresentative.schemeProducts (h : AtRepresentative d x₀ c l n w) (hne : n ≠ 1) :
    SchemeProducts d x₀ c l := by
  obtain ⟨hn, ho, hw, _, k, y, v, hk, hy, ho', hv, s, π, hs, anti, θ, f, hθ, D, dM, ρ, hρ,
    plus, base, dQ, j, pr, hj, hj', hρj, m, a, b, z, zM, lab, hz, hm, ht, N, L, _, _⟩ := h
  let redN := central_reductive red d hs
  let := f.target_finite redN
  exact ⟨n, y, w, v, hn, ho, hw, hy, ho', hv, s, π, hs, anti, k, hk, θ, f, hθ, D, dM, ρ, hρ,
    plus, base, dQ, j, pr, hj, hj', hρj, m, a, b, z, lab, hz, N.involutions.closed.model,
    (ht hne).2, L.involutions.closed.model, L.nullcone.closed.model, f.central_isogeny redN,
    (ht hne).1, zM, hm, N.tate.closed.model, L.tate.closed.model, L.ext.closed.model⟩

end
end MarkBridge

#print axioms MarkBridge.AtRepresentative
#print axioms MarkBridge.of_models
#print axioms MarkBridge.interval
#print axioms MarkBridge.AtRepresentative.schemeProducts
