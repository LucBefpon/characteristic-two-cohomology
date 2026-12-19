import CharTwo.BarRestriction

/-!
# The derived restriction criterion

A class is the restriction of another class exactly when the square
between the two chain endomorphisms and the comparison map of
resolutions commutes up to an equivariant homotopy.
-/

namespace CharTwo.Bar.Resolution
noncomputable section
variable {K A B : Type} [Field K] [CharP K 2] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  [Module.Finite K A] [Module.Finite K B]
  {ε : A →ₐ[K] K} {θ : B →ₐ[K] K} (F : A →ₐ[K] B) (hF : ∀ a, θ (F a) = ε a)
  (T : chainMaps θ) (S : chainMaps ε)

local notation "P" => cochainMap (augmentationMap F hF)
local notation "R" => restrictI F hF

/-- Homotopy between the two composites in the restriction square. -/
def RestrictionHomotopy : Prop :=
  ∃ H : I θ →ₗ[K] I ε, (∀ a x, H (F a • x) = a • H x) ∧
    ∀ x, δ ε (H x) + H (δ θ x) = R (T.val x) - S.val (R x)

theorem restrictExt_homotopy
    (h : restrictExt F hF (homotopyClass θ T) = homotopyClass ε S) :
    RestrictionHomotopy F hF T S := by
  let f : cycles K (V θ) := ⟨base θ T.val, base_cycle θ T⟩
  have hc : homotopyClass ε (liftCycles ε (mapCycles (augmentationMap F hF) f)) =
      homotopyClass ε S := by
    rw [← (restrictExt_lifts F hF f).1, ← h]
    exact congrArg (restrictExt F hF) (toExt_base θ T)
  obtain ⟨D, hD⟩ := (class_eq_iff ε).mp hc
  obtain ⟨U, hU, _⟩ := homotopic_lift θ (diff_chainMap θ T)
  let H := (R).comp (U.restrictScalars K) + (D.restrictScalars K).comp (R)
  refine ⟨H, ?_, ?_⟩
  · intro a x
    change R (U (F a • x)) + D (R (F a • x)) = a • (R (U x) + D (R x))
    rw [map_smul, restrictI_act, restrictI_act, map_smul, smul_add]
  · intro x
    have h₁ : R (δ θ (U x) + U (δ θ x)) = R (T.val x) - lift ε (P f.val) (R x) := by
      rw [← diff_apply, hU, LinearMap.sub_apply, map_sub, restrictI_lift]
    have h₂ : δ ε (D (R x)) + D (δ ε (R x)) = lift ε (P f.val) (R x) - S.val (R x) :=
      LinearMap.congr_fun hD _
    change δ ε (R (U x) + D (R x)) + (R (U (δ θ x)) + D (R (δ θ x))) = _
    rw [map_add, ← restrictI_differential, restrictI_differential F hF x, add_add_add_comm,
      ← map_add (R), h₁, h₂, sub_add_sub_cancel]

theorem homotopy_restrictExt (h : RestrictionHomotopy F hF T S) :
    restrictExt F hF (homotopyClass θ T) = homotopyClass ε S := by
  obtain ⟨H, hact, he⟩ := h
  have hv : H (η θ) = embed ε (H (η θ) 1) := by
    apply (invariant_iff ε _).mp
    intro a
    rw [← hact, η_act, hF, map_smul]
  have hb := he (η θ)
  rw [δ_η, map_zero, add_zero, restrictI_η, value_η θ T.val, value_η ε S.val, restrictI_embed,
    hv, δ_embed, ← map_sub (embed ε)] at hb
  rw [← toExt_base θ T, ← toExt_base ε S]
  let t : cycles K (V θ) := ⟨base θ T.val, base_cycle θ T⟩
  let s : cycles K (V ε) := ⟨base ε S.val, base_cycle ε S⟩
  have heq : cls K (V ε) (mapCycles (augmentationMap F hF) t) = cls K (V ε) s :=
    cls_eq_iff.mpr ⟨H (η θ) 1, embed_injective ε hb⟩
  exact (restrictExt_natural F hF (cls K (V θ) t)).trans (congrArg (extEquiv ε) heq)

/-- The characterization refers only to the actual restriction map on
resolutions and to equivariant chain homotopy. -/
theorem restrictExt_iff :
    restrictExt F hF (homotopyClass θ T) = homotopyClass ε S ↔
      RestrictionHomotopy F hF T S :=
  ⟨restrictExt_homotopy F hF T S, homotopy_restrictExt F hF T S⟩

end
end CharTwo.Bar.Resolution
