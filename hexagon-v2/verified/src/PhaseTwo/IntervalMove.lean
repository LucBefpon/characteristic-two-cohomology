import PhaseTwo.IntervalGerm
import PhaseTwo.RepProductMove

/-! # Moving along the residual orbit inside a pointed product -/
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


open _root_.PhaseTwo.Slice

theorem group_meet {x₀ : Null G} (h : On red x (expPoint red x₀).val)
    (b : GroupCoord red x) (hb : groupOne red x b ≠ 0) :
    ∃ (u : GroupCoord red x →ₐ[K] K) (q : G.Point K),
      u.comp (groupRestrict red x) = q.eval ∧ IsConj (expPoint red x₀).val q ∧ u b ≠ 0 := by
  obtain ⟨a,rfl⟩ := group_surj red x b
  have hne : groupRestrict red x₀ a ≠ 0 := by
    intro ha
    apply hb
    rw [groupOne_apply,← groupOne_apply red x₀,ha,map_zero]
  rw [ne_eq,group_zero] at hne
  obtain ⟨g,hg⟩ := not_forall.mp hne
  obtain ⟨u,hu⟩ := h.conj g
  exact ⟨u,_,hu,isConj_iff.mpr ⟨g,rfl⟩,by rw [← AlgHom.comp_apply,hu];exact hg⟩

theorem group_transport_source {x₀ : Null G} {q : G.Point K}
    {u u' : GroupCoord red x →ₐ[K] K}
    (hu : u.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hu' : u'.comp (groupRestrict red x) = q.eval)
    (hc : IsConj (expPoint red x₀).val q)
    {j : ℕ} {p : B →ₐ[K] K} (h : ModelAt p (origin u' j)) : ModelAt p (origin u j) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp hc
  let Y := groupAction red x
  let e := AlgEquiv.ofAlgHom (Y.act g⁻¹) (Y.act g)
    (by rw [← Y.act_mul,inv_mul_cancel,Y.act_one])
    (by rw [← Y.act_mul,mul_inv_cancel,Y.act_one])
  apply h.source_equiv (MvPolynomial.mapAlgEquiv (Fin j) e)
  exact (origin_map e.toAlgHom u j).trans
    (congrArg (fun v => origin v j) (on_unique (group_mark g hu) hu'))

section

variable {ι : Type} {r : ℕ}
    {d' : Space ι r B} {k : B →ₐ[K] K}
    {v : Localization.Away d' →ₐ[K] K}

omit [CharP K 2] [IsAlgClosed K] in
theorem open_move (hv : v.comp (loc K d') = originAt k ι r)
    (t : Localization.Away d') (ht : v t = 1) :
    ∃ b : B, k b ≠ 0 ∧ ∀ u : B →ₐ[K] K, u b ≠ 0 →
      ∃ w : Localization.Away d' →ₐ[K] K, w.comp (loc K d') = originAt u ι r ∧ w t ≠ 0 := by
  obtain ⟨⟨a,⟨_,⟨j,rfl⟩⟩⟩,he⟩ := IsLocalization.surj (Submonoid.powers d') t
  change t * loc K d' (d'^j) = loc K d' a at he
  let h := poly (AlgHom.id K B) (0 : ι ⊕ Fin r → B)
  have hh (u : B →ₐ[K] K) : u.comp h = originAt u ι r := by
    rw [show h = _ from rfl,comp_poly,originAt,poly_eq]
    exact ⟨rfl,funext fun _ => map_zero u⟩
  refine ⟨h (a*d'),?_,?_⟩
  · change (k.comp h) (a*d') ≠ 0
    rw [hh,← hv,AlgHom.comp_apply,map_mul,← he,map_mul,map_mul,ht,one_mul,map_pow,map_pow]
    have hu := ((loc_unit K d').map v).ne_zero
    exact mul_ne_zero (pow_ne_zero _ hu) hu
  intro u hu
  change (u.comp h) (a*d') ≠ 0 at hu
  rw [hh,map_mul] at hu
  have h' := IsUnit.mk0 _ (right_ne_zero_of_mul hu)
  let w := awayLiftAlgHom (originAt u ι r) h'
  have hw : w.comp (loc K d') = originAt u ι r := loc_eval h'
  refine ⟨w,hw,fun hz => left_ne_zero_of_mul hu ?_⟩
  rw [← hw,AlgHom.comp_apply,← he,map_mul,hz,zero_mul]

end


end
end PhaseTwo.Interval
