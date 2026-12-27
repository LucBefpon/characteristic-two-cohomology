import PhaseTwo.ManuscriptIntervalChart

/-! # Corollary 9.4. Characterizing a chart by evaluation on the group -/

namespace PhaseTwo.ManuscriptInterval
open _root_.PhaseTwo.Spectrum
open _root_.PhaseTwo.Interval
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


open CharTwo.Extension.OrbitGeometry CharTwo.Extension.Rigidity
variable [Algebra.FiniteType K B] {N : AffineGroup K B}
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {j : N.Hom G} {U : N.Torus F.rank} {S : N.Torus s} {θ : N.Hom N}
    {D : (Hull.scheme (fixed θ)).Flag} {dM : D.Data}
    {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ}
    {m : (Hull.scheme (fixed θ)).Point K}
    {u : D.P ≃ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
    {redM : (Hull.scheme (fixed θ)).Reductive} {zM : Null (Hull.scheme (fixed θ))}
    {sep : N.separating} {fac : Factors (fixed θ) S θ}
    [Algebra.FiniteType K (N.rightInvariants S.τ.range)]
    {redQ : (quotientGroup sep fac.central).Reductive} {z : Null (quotientGroup sep fac.central)}
    {k : GroupCoord red x →ₐ[K] K} {ι : Type} [Fintype ι] {a : Frame S} {V : Motion G ι}
    {l₀ : Coordinates a (baseI sep fac.central) ι}
    {φ : G.Involutions →ₐ[K] Piece a (baseI sep fac.central) ι}
    {i : GroupCoord red x →ₐ[K] Piece a (groupProjection redQ z) ι}


def Induced (c : CocharacterForm F w π ρ) (U : N.Torus F.rank) (θ : N.Hom N)
    (V : Motion G ι) (j : N.Hom G) (n : G.Point K)
    (k : GroupCoord red x →ₐ[K] K) (redM : (Hull.scheme (fixed θ)).Reductive)
    (zM : Null (Hull.scheme (fixed θ))) : Prop :=
  let y := OpenProduct.origin (groupMark (groupOne redM zM)) ι (a_w w) (s-a_w w)
  ∃ ψ : groupRing red x →ₐ[K] OpenProduct ι (a_w w) (s-a_w w) (groupRing redM zM),
    JetAt ψ y ∧ y.comp ψ = groupMark k ∧
    ∀ (a : A) (b : G.H), Inversion.restrict G.σ a = G.evalT (splitting red (G.barExt b)) →
      OpenProduct.invariantMap ι (a_w w) (s-a_w w) (groupRing redM zM).val (ψ (cupG red x b)) =
        (c.graphValue U θ (groupProjection redM zM) V j n).eval a

theorem induced (c : CocharacterForm F w π ρ) (red : G.Reductive) (redN : N.Reductive) (d : F.Data) (dM : D.Data)
    (h : Anti F w n hs) (p : Plus F w n hρ)
    (hj : ∀ t, j.point (U.τ t) = F.T.τ t)
    (hθ : j.comp θ = (conjugate n).comp j) (hn : n^2 = 1)
    (tp : TorusPosition F w π U S θ)
    (hp : Toral.Relative F D π ρ v u (j.comp (Hull.incl (fixed θ))) n m)
    (hy : IsConj (expPoint red x).val y) (hv : F.Implements y v.toLinearMap)
    (hm : (expPoint redM zM).val = m) (hu : D.Implements m u.toLinearMap)
    (hz : (expPoint redQ z).val = (fac.map sep).point m)
    (hc : Fintype.card ι = p_w d w) (ha : p_w d w + p_w dM u = p_w d v)
    (hφ : φ.comp (Inversion.restrict G.σ) = l₀.immersion.comp (ambient V j n))
    (hi : i.comp (groupRes red x) = (down (groupRes redQ z) a (baseI sep fac.central) ι).comp φ)
    (hi' : Function.Injective i)
    (hjet : JetAt i (mark (Toral.quotient_origin (fac := fac) redQ z) a ι))
    (hmark : (mark (Toral.quotient_origin (fac := fac) redQ z) a ι).comp i = k) :
    Induced c U θ V j n k redM zM := by
  let := group_domain redM zM
  let := group_domain redQ z
  let := group_finite redQ z
  let := piece_type (ι := ι) a (groupProjection redQ z)
  let := piece_domain (ι := ι) (d := a) (Toral.quotient_origin (fac := fac) redQ z)
  let := OpenProduct.domain ι (a_w w) (s-a_w w) (GroupCoord redM zM)
  obtain ⟨l⟩ := coordinates a (groupProjection redQ z) ι
  let t := Toral.discValue a (c.chartValue U θ (groupProjection redM zM) ι)
  let y' := OpenProduct.origin (groupOne redM zM) ι (a_w w) (s-a_w w)
  have ht : y' t = 1 := Toral.disc_origin c U ι redM zM a
  have ht' : t ≠ 0 := fun h => zero_ne_one ((map_zero y').symm.trans (h ▸ ht))
  let := Toral.away_domain ht'
  have h₁ : (expPoint redQ z).val = (fac.map sep).point (expPoint redM zM).val := by
    rw [hm,hz]
  obtain ⟨r,hr,hs',he,hr'⟩ := Toral.comparison redN h p c tp h₁ l
  have hdeg := Toral.comparison_degree red redN d dM h p c tp fac hj hθ hp hm hr he
  have hg := Toral.comparison_invariants (fac := fac) hφ hi he tp hθ hn
  obtain ⟨ψ,hψ,he',hjet'⟩ := chart_graph d dM hy hv hm hu (by rw [hc,ha]) hi' hjet hmark
    hr hs' (show IsUnit (y' t) by rw [ht];exact isUnit_one) hr' hg hdeg
  have eq := Toral.graph_agrees (fac := fac) hφ hi he
  refine ⟨ψ,hjet',he',fun u b hb => ?_⟩
  apply Toral.loc_inj K t
  refine (DFunLike.congr_fun hψ (cupG red x b)).trans ?_
  change r (i (cupG red x b).val) = _
  rw [cupG_apply,← hb]
  exact DFunLike.congr_fun eq u

end
end PhaseTwo.ManuscriptInterval
