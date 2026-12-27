import PhaseTwo.ChartModel

/-! # Composing principal-open pointed charts -/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.ExtensionA204.IntegrationDischarge
variable {S C : Type} [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
variable {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}
    {f : R →ₐ[K] B} {g : B →ₐ[K] C}

/-- Shrink a principal chart to invert a further element. -/
theorem shrink_open {d : C} (v : Localization.Away d →ₐ[K] K)
    (b : Localization.Away d) (hb : IsUnit (v b)) :
    ∃ (a : C) (w : Localization.Away a →ₐ[K] K)
      (i : Localization.Away d →ₐ[K] Localization.Away a),
      w.comp (loc K a) = v.comp (loc K d) ∧ w.comp i = v ∧ JetAt i w ∧ IsUnit (i b) := by
  obtain ⟨⟨c,⟨_,⟨j,rfl⟩⟩⟩,he⟩ := IsLocalization.surj (Submonoid.powers d) b
  change b * loc K d (d^j) = loc K d c at he
  have hd : IsUnit (v (loc K d d)) := (loc_unit K d).map v
  have hv : IsUnit ((v.comp (loc K d)) (c*d)) := by
    rw [AlgHom.comp_apply,map_mul,← he,map_mul,map_mul,map_pow,map_pow]
    exact (hb.mul (hd.pow _)).mul hd
  let a := c*d
  let w := awayLiftAlgHom (v.comp (loc K d)) hv
  have hw : w.comp (loc K a) = v.comp (loc K d) := loc_eval hv
  have ha : IsUnit (loc K a c) ∧ IsUnit (loc K a d) := by
    rw [← IsUnit.mul_iff,← map_mul]
    exact loc_unit K a
  let i := awayLiftAlgHom (loc K a) ha.2
  have hi : i.comp (loc K d) = loc K a := loc_eval ha.2
  refine ⟨a,w,i,hw,loc_ext (by rw [AlgHom.comp_assoc,hi,hw]),?_,?_⟩
  · exact jet_ascend (by rw [hi];exact loc_jet w) (loc_jet _)
  have hc : IsUnit (i (loc K d c)) := (DFunLike.congr_fun hi c).symm ▸ ha.1
  rw [← he,map_mul,IsUnit.mul_iff] at hc
  exact hc.1

theorem ModelAt.restrict {t : B} {u : Localization.Away t →ₐ[K] K}
    (h : ModelAt y z) (hu : u.comp (loc K t) = y) : ModelAt u z := by
  obtain ⟨d,v,f,hv,hv',hf⟩ := h
  have hut : IsUnit (v (f t)) := by
    change IsUnit ((v.comp f) t)
    rw [hv',← hu]
    exact (loc_unit K t).map u
  obtain ⟨a,w,i,hw,hi,hj,ha⟩ := shrink_open v (f t) hut
  let g := awayLiftAlgHom (i.comp f) (show IsUnit ((i.comp f) t) from ha)
  have hg : g.comp (loc K t) = i.comp f := loc_eval _
  refine ⟨a,w,g,hw.trans hv,loc_ext ?_,jet_ascend ?_ (loc_jet _)⟩
  · rw [AlgHom.comp_assoc,hg,← AlgHom.comp_assoc,hi,hv',hu]
  rw [hg]
  exact hj.comp (by rwa [hi])

theorem ModelAt.trans (h : ModelAt x y) (h' : ModelAt y z) : ModelAt x z := by
  obtain ⟨t,u,f,hu,hu',hf⟩ := h
  exact (h'.restrict hu).target_jet hf hu'

theorem ModelAt.refl (x : R →ₐ[K] K) : ModelAt x x :=
  ModelAt.of_jet (JetAt.of_equiv (AlgEquiv.refl (R := K) (A₁ := R)) x) rfl


end
end PhaseTwo.Chart
