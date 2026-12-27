import PhaseTwo.ManuscriptIntervalDescent

/-! # Corollary 9.4. Recovering the map of the invariant product -/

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

variable [Algebra.FiniteType K B] {M : AffineGroup K B} {D : M.Flag} {dM : D.Data}
    {e : M.Hom G} {ρ : F.P →ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
    {m m' : M.Point K} {u : D.P ≃ₗ[ℤ] D.P}

open CharTwo.Extension.OrbitGeometry CharTwo.Extension.Rigidity
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
variable {redM : M.Reductive} {zM : Null M} {hρ : Function.Surjective ρ}

open CharTwo.ExtensionA204.IntegrationDischarge
variable {ι : Type} [Fintype ι] {p q l : ℕ}
    {k : GroupCoord red x →ₐ[K] K}
    {a : C →ₐ[K] K} {φ : GroupCoord red x →ₐ[K] C}
    {t : OpenProduct ι p q (GroupCoord redM zM)}
    {r : C →ₐ[K] Localization.Away t}

variable [Algebra.FiniteType K C] [IsDomain C]

theorem chart_graph (d : F.Data) (dM : D.Data)
    (hy : IsConj (expPoint red x).val y) (hv : F.Implements y v.toLinearMap)
    (hm : (expPoint redM zM).val = m) (hu : D.Implements m u.toLinearMap)
    (hp : Fintype.card ι + p_w dM u = p_w d v)
    (hi : Function.Injective φ) (hφ : JetAt φ a) (ha : a.comp φ = k)
    (hr : Function.Injective r) (hr' : Local.Squares r.toRingHom)
    (ht : IsUnit (OpenProduct.origin (groupOne redM zM) ι p q t))
    (he : (awayLiftAlgHom (OpenProduct.origin (groupOne redM zM) ι p q) ht).comp r = a)
    (hc : ∀ b : groupRing red x, r (φ b.val) ∈ ((loc K t).comp
      (OpenProduct.invariantMap ι p q (groupRing redM zM).val)).range)
    [IsDomain (Localization.Away t)]
    (hdeg : Degree.degree r.toRingHom hr * 2 ^ a_w v ≤ 2 ^ (p + a_w u)) :
    ∃ ψ : groupRing red x →ₐ[K] OpenProduct ι p q (groupRing redM zM),
      ((loc K t).comp (OpenProduct.invariantMap ι p q (groupRing redM zM).val)).comp ψ =
        r.comp (φ.comp (groupRing red x).val) ∧
      (OpenProduct.origin (groupMark (groupOne redM zM)) ι p q).comp ψ = groupMark k ∧
      JetAt ψ (OpenProduct.origin (groupMark (groupOne redM zM)) ι p q) := by
  let := group_domain red x
  let := group_domain redM zM
  let := group_finite red x
  let := group_finite redM zM
  obtain ⟨hB,hB'⟩ := group_properties red x
  let := OpenProduct.domain ι p q (GroupCoord redM zM)
  let := OpenProduct.domain ι p q (groupRing redM zM)
  let := OpenProduct.finite_type K ι p q (GroupCoord redM zM)
  let g := OpenProduct.invariantMap ι p q (groupRing redM zM).val
  have hg : Function.Injective g := OpenProduct.invariantMap_inj ι p q Subtype.val_injective
  have hs := OpenProduct.invariantMap_squares ι p q (groupRing_squares redM zM)
  have hd : Degree.degree (groupRing red x).val.toRingHom Subtype.val_injective *
      Degree.degree r.toRingHom hr ≤ Degree.degree g.toRingHom hg := by
    have heM := group_degree redM dM (show IsConj (expPoint redM zM).val m from
      hm ▸ IsConj.refl _) hu
    have hdg : Degree.degree g.toRingHom hg = 2 ^ (Fintype.card ι + p) *
        Degree.degree (groupRing redM zM).val.toRingHom Subtype.val_injective :=
      OpenProduct.invariantMap_degree ι p q Subtype.val_injective
    rw [group_degree red d hy hv,hdg,heM]
    exact exponent_bound hp hdeg
  obtain ⟨ψ,hψ,he',hjet⟩ := descend_graph hB' Subtype.val_injective
    (groupRing_squares red x) hi hφ hr hr' hg hs hc ht he hd
  rw [show g = _ from rfl,OpenProduct.origin_invariantMap] at he' hjet
  rw [← AlgHom.comp_assoc a,ha] at he'
  exact ⟨ψ,hψ,he',hjet⟩

end
end PhaseTwo.ManuscriptInterval
