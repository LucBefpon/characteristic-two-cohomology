import CharTwo.LocalTorusNormal

/-!
# Automatic reductivity for an integral group with full reduced root data

A rational connected normal unipotent subgroup, after adjoining the
torus, cannot acquire any root direction. Such a direction would
supply both opposite parameters by reflection and then the coroot
torus by the Gauss identity. The subgroup is thus trivial. The
specialization theorem promotes the result to every extension field.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P}
    {H : Subgroup (G.Point K)} {v : G.lie}

theorem Root.coroot_in (q : d.Root a) (hp : ∀ x, q.plus.u x ∈ H)
    (hm : ∀ x, q.minus.u x ∈ H) (z : Kˣ) : F.T.τ (cocharacter (d.coroot a) z) ∈ H := by
  have hn : q.n ∈ H := by
    rw [q.representative]
    exact H.mul_mem (H.mul_mem (hp _) (hm _)) (hp _)
  rw [← q.coroot_identity]
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hn (hp _)) (H.inv_mem hn))
    (H.mul_mem (H.mul_mem (hp _) (hm _)) (H.inv_mem (hp _)))) (hp _)

theorem Root.not_unipotent [Infinite K] (q : d.Root a) (ha : a ∈ d.roots)
    (hu : G.Unipotent H) (hp : ∀ x, q.plus.u x ∈ H) (hm : ∀ x, q.minus.u x ∈ H) : False := by
  have he (z : Kˣ) : z^(2 : ℤ) = 1 := by
    have hz := F.T.no_unipotent (show F.T.τ (cocharacter (d.coroot a) z) ∈ F.T.τ.range from
      ⟨_,rfl⟩) (hu _ (q.coroot_in hp hm z))
    have hh := F.T.injective (hz.trans (map_one _).symm)
    rw [← (d.reflection _ ha).1,← character_pair,hh,character_one]
  exact (by decide : (2 : ℤ) ≠ 0) (powers_separate he)

namespace RootRank
variable [IsAlgClosed K] [Algebra.FiniteType K A]
    (h : d.RootRank) (hr : d.NoDouble)
    (hn : H.Normal) (hh : G.Closed (H : Set (G.Point K)))
    (hc : G.Connected (H : Set (G.Point K))) (hu : G.Unipotent H)

include h hr hn hh hc hu

theorem forbidden_positive (q : d.Root a) (ha : a ∈ d.roots) (hv : v ∈ subgroupLie H)
    (hw : F.T.Weight a v) (hv' : v ≠ 0) : False := by
  have hw' := q.implements.adjoint hw
  rw [d.reflection_neg _ ha] at hw'
  exact q.not_unipotent ha hu
    (h.normal_line hr hn hh hc hu (positive_signed ha) hv hw hv' q.plus)
    (h.normal_line hr hn hh hc hu (negative_signed ha) (Hull.normal_ad hn hv q.n) hw'
      ((localAdEquiv q.n).map_ne_zero_iff.mpr hv') q.minus)

theorem forbidden_negative (q : d.Root a) (ha : a ∈ d.roots) (hv : v ∈ subgroupLie H)
    (hw : F.T.Weight (-a) v) (hv' : v ≠ 0) : False := by
  have hw' := q.implements.adjoint hw
  rw [map_neg,d.reflection_neg _ ha,neg_neg] at hw'
  exact h.forbidden_positive hr hn hh hc hu q ha (Hull.normal_ad hn hv q.n) hw'
    ((localAdEquiv q.n).map_ne_zero_iff.mpr hv')

omit hn hh hc hu
variable [IsDomain A]

theorem rationalRadical : Hull.RationalRadical G := by
  intro H hn hh hc hu
  have he : F.T.τ.range ⊔ H ≤ F.T.τ.range := by
    apply F.T.generate (Hull.connected_sup F.T.connected_points hc) (le_inf le_sup_left le_rfl) h.central
    intro a ha v hv hv' hw
    have hs := h.support a ha v hv' hw
    have hl := h.sup_weight hr hn hh hc hu ((d.mem_signedRoots _).mpr hs) hv hw
    exfalso
    rcases hs with ha|ha
    · exact h.forbidden_positive hr hn hh hc hu (h.choices hr _ ha) ha hl hw hv'
    exact h.forbidden_negative hr hn hh hc hu (h.choices hr _ ha) ha hl (by rwa [neg_neg]) hv'
  exact (Subgroup.eq_bot_iff_forall _).mpr fun x hx =>
    F.T.no_unipotent (he (show x ∈ F.T.τ.range ⊔ H from (show H ≤ F.T.τ.range ⊔ H from le_sup_right) hx)) (hu x hx)

theorem reductive : G.Reductive := by
  have hc := G.separating_of_reduced.geometric
  exact ⟨G.smooth_of_domain,hc,(h.rationalRadical hr).geometric (hc K)⟩

end RootRank
end
end CharTwo.AffineGroup.Flag.Data
