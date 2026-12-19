import CharTwo.BarExtDegree

/-!
# Restriction of the normalized resolution

Precomposing every input of the injective resolution, including the
final algebra argument, gives the comparison map from the restriction
of a resolution to the resolution of the restricted trivial module.
This map lifts the identity and intertwines left cup multiplication.
-/

namespace CharTwo.Bar.Resolution
noncomputable section
variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  {ε : A →ₐ[K] K} {θ : B →ₐ[K] K} (F : A →ₐ[K] B) (hF : ∀ a, θ (F a) = ε a)

local notation "P" => cochainMap (augmentationMap F hF)

/-- The map of total resolutions over the augmented algebra map. -/
def restrictI : I θ →ₗ[K] I ε where
  toFun x := Coind.ofLin ((P).toLinearMap.comp (x.lin.comp F.toLinearMap))
  map_add' x y := Coind.ext fun a => map_add P (x (F a)) (y (F a))
  map_smul' c x := Coind.ext fun a => map_smul P c (x (F a))

@[simp] theorem restrictI_apply (x : I θ) (a : A) :
    restrictI F hF x a = P (x (F a)) := rfl

theorem restrictI_act (x : I θ) (a : A) :
    restrictI F hF (F a • x) = a • restrictI F hF x := by
  apply Coind.ext
  intro b
  rw [restrictI_apply, Coind.act_apply, Coind.act_apply, restrictI_apply, map_mul F]

theorem restrictI_degree (n : ℕ) {x : I θ} (hx : x ∈ term θ n) :
    restrictI F hF x ∈ term ε n :=
  fun a => cochainMap_mem _ ((mem_term θ).mp hx (F a))

@[simp] theorem restrictI_embed (f : C θ) :
    restrictI F hF (embed θ f) = embed ε (P f) := by
  apply Coind.ext
  intro a
  rw [restrictI_apply, embed_apply, map_smul, hF, embed_apply]

@[simp] theorem restrictI_η : restrictI F hF (η θ) = η ε := by
  rw [η, restrictI_embed, map_one]
  rfl

theorem restrictI_start (c : K) :
    restrictI F hF (start θ (c : Ground θ)).val = (start ε (c : Ground ε)).val := by
  change restrictI F hF (c • η θ) = c • η ε
  rw [map_smul, restrictI_η]

theorem restrictI_lift (f : C θ) (x : I θ) :
    restrictI F hF (lift θ f x) = lift ε (P f) (restrictI F hF x) := by
  apply Coind.ext
  intro a
  rw [restrictI_apply, lift_apply, map_mul, lift_apply, restrictI_apply]

variable [Module.Finite K A] [Module.Finite K B]

theorem restrictI_last (x : I θ) (a : A) :
    P (endValue θ x (F a)) = endValue ε (restrictI F hF x) a := by
  apply Cochain.ext
  intro l
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l y _ =>
    rw [cochainMap_apply, List.map_append, List.map_singleton, endValue_last,
      augmentationMap_apply, endValue_last, restrictI_apply, map_mul F, cochainMap_apply]

theorem restrictI_differential (x : I θ) :
    restrictI F hF (δ θ x) = δ ε (restrictI F hF x) := by
  apply Coind.ext
  intro a
  rw [restrictI_apply, δ_apply, map_add, restrictI_last, δ_apply, restrictI_apply, d_cochainMap]

variable [CharP K 2]

/-- Restriction on the injective-resolution definition of Ext, via the
multiplicative comparison with normalized cochains. -/
def restrictExt : Ext θ →ₐ[K] Ext ε :=
  (toExt ε).comp ((augmentedMap F hF).comp (extEquiv θ).symm.toAlgHom)

theorem restrictExt_natural (x : augmented θ) :
    restrictExt F hF (extEquiv θ x) = extEquiv ε (augmentedMap F hF x) := by
  rw [restrictExt, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply]
  rfl

theorem restrictExt_degree {x : Ext θ} {q : ℕ} (hx : x ∈ extDegree θ q) :
    restrictExt F hF x ∈ extDegree ε q := by
  rw [← extEquiv_degree] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨_, map_mem_degree _ hy, (restrictExt_natural F hF y).symm⟩

/-- Left cup lifts pull back to the corresponding lifts and the
comparison square commutes on the nose. -/
theorem restrictExt_lifts (f : cycles K (V θ)) :
    restrictExt F hF (homotopyClass θ (liftCycles θ f)) =
        homotopyClass ε (liftCycles ε (mapCycles (augmentationMap F hF) f)) ∧
    ∀ x, restrictI F hF ((liftCycles θ f).val x) =
      (liftCycles ε (mapCycles (augmentationMap F hF) f)).val (restrictI F hF x) :=
  ⟨restrictExt_natural F hF (cls K (V θ) f), restrictI_lift F hF f.val⟩

end
end CharTwo.Bar.Resolution
