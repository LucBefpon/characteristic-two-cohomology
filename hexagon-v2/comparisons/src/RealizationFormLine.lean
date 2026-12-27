import RealizationPullback

/-! # The invariant forms and the effect of changing realization

A nondegenerate form identifies the module with its dual. Another
invariant bilinear form must take the highest vector to the same line.
Simplicity then determines the entire form including its scalar.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {M : Type} [AddCommGroup M] [Module L M] (V : H.Representation M)
variable {Q R : M →ₗ[L] Module.Dual L M}

theorem move_form (h : ∀ (s : H.Point L) x y, Q (V.onPoints s x) (V.onPoints s y) = Q x y)
    (s : H.Point L) (x y : M) : Q (V.onPoints s x) y = Q x (V.onPoints s⁻¹ y) := by
  have he := h s x (V.onPoints s⁻¹ y)
  rwa [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at he

variable [Infinite L] [Algebra.FiniteType L B] [IsDomain B]
  (g : Geometry E) {v : M} {a : D.P} (hv : Highest E V a v) (hs : SimpleAction V.onPoints)
  (hQ : Form V Q)
include g hv hs hQ

theorem form_scalar
    (hR : ∀ (s : H.Point L) x y, R (V.onPoints s x) (V.onPoints s y) = R x y) :
    ∃! c : L, ∀ x y, R x y = c * Q x y := by
  let := finiteOfHighest g hv hs
  have hi : Function.Injective Q := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact hQ.left x fun y => LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
  have ho : Function.Surjective Q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (@Subspace.dual_finrank_eq L M _ _ _).symm).mp hi
  obtain ⟨z,hz⟩ := ho (R v)
  have he (s : H.Point L) : Q (V.onPoints s z) = R (V.onPoints s v) := by
    apply LinearMap.ext
    intro y
    rw [move_form V hQ.invariant,move_form V hR,hz]
  obtain ⟨c,hc⟩ := hv.upperLine g hs (w := z) (by
    intro s h
    apply hi
    rw [he,hv.fixed g.support.positive h,hz])
  have ht : LinearMap.ker (R - c • Q) = ⊤ := by
    apply hs.span hv.nonzero
    intro s
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,← he,hc,map_smul,
      map_smul,LinearMap.smul_apply]
  have hr : R = c • Q := sub_eq_zero.mp (LinearMap.ker_eq_top.mp ht)
  refine ⟨c,fun x y => by rw [hr,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul],?_⟩
  intro b hb
  obtain ⟨y,hy⟩ : ∃ y, Q v y ≠ 0 := by
    by_contra! h
    exact hv.nonzero (hQ.left _ h)
  apply mul_right_cancel₀ hy
  rw [← hb,hr,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul]

variable {C : Type} [CommRing C] [Algebra L C] {H' : AffineGroup L C}
  {D' : H'.Flag} {E' : D'.Data}
variable {N : Type} [AddCommGroup N] [Module L N] (W : H'.Representation N)

theorem transport_form (f : H.Hom H') (u : M ≃ₗ[L] N)
    (hu : V.Intertwines (W.pullAlong f) u.toLinearMap)
    {S : N →ₗ[L] Module.Dual L N} (hS : Form W S) :
    ∃! c : L, c ≠ 0 ∧ ∀ x y, S (u x) (u y) = c * Q x y := by
  let R := S.compl₁₂ u.toLinearMap u.toLinearMap
  have he (s : H.Point L) (x : M) : W.onPoints (f.point s) (u x) = u (V.onPoints s x) := by
    rw [← pull_action]
    exact (Representation.intertwines_points g.separating _ _ _).mp hu s x
  have hr (s : H.Point L) (x y : M) : R (V.onPoints s x) (V.onPoints s y) = R x y := by
    change S (u (V.onPoints s x)) (u (V.onPoints s y)) = S (u x) (u y)
    rw [← he,← he,hS.invariant]
  obtain ⟨c,hc,ht⟩ := form_scalar V g hv hs hQ hr
  refine ⟨c,⟨?_,hc⟩,fun b hb => ht b hb.2⟩
  intro h
  apply (u.map_ne_zero_iff.mpr hv.nonzero)
  apply hS.left
  intro y
  obtain ⟨x,rfl⟩ := u.surjective y
  exact (hc v x).trans (by rw [h,zero_mul])

#print axioms form_scalar
#print axioms transport_form
end PhaseTwo.Manuscript.Forms.Comparison
