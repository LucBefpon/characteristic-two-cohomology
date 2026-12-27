import CharTwo.LocalSplitting

/-!
# Transport of kernel modulo image

A linear isomorphism intertwining two square-zero operators up to a
nonzero scalar induces an isomorphism of the actual quotients and
identifies their ranks.
-/

namespace CharTwo.Local.Operator
noncomputable section
set_option autoImplicit false

variable {K W V : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] {T : Operator K W} {U : Operator K V}

theorem count (T : Operator K W) [Module.Finite K W] :
    Module.finrank K W = Module.finrank K T.Residue + 2 * Module.finrank K T.image := by
  have h := T.coordinates.finrank_eq
  rw [Module.finrank_prod,Module.finrank_prod] at h
  omega

def Intertwines (T : Operator K W) (U : Operator K V) (e : W ≃ₗ[K] V) (c : K) : Prop :=
  c ≠ 0 ∧ ∀ w : W, U.δ (e w) = c • e (T.δ w)

namespace Intertwines
variable {e : W ≃ₗ[K] V} {c : K} (h : T.Intertwines U e c)
include h

theorem image_iff (w : W) : w ∈ T.image ↔ e w ∈ U.image := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨c⁻¹ • e v,by rw [map_smul,h.2,inv_smul_smul₀ h.1]⟩
  rintro ⟨v,hv⟩
  obtain ⟨u,rfl⟩ := e.surjective v
  exact ⟨c • u,e.injective (by rw [map_smul,map_smul,← h.2,hv])⟩

theorem kernel_iff (w : W) : w ∈ T.kernel ↔ e w ∈ U.kernel := by
  rw [LinearMap.mem_ker,LinearMap.mem_ker,h.2,smul_eq_zero,or_iff_right h.1,e.map_eq_zero_iff]

theorem image_eq : T.image.map e.toLinearMap = U.image := by
  ext v
  obtain ⟨w,rfl⟩ := e.surjective v
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,h.image_iff]

theorem kernel_eq : T.kernel.map e.toLinearMap = U.kernel := by
  ext v
  obtain ⟨w,rfl⟩ := e.surjective v
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,h.kernel_iff]

def kernel : T.kernel ≃ₗ[K] U.kernel := e.ofSubmodules _ _ h.kernel_eq

theorem kernel_val (w : T.kernel) : (h.kernel w).val = e w.val := rfl

theorem inside : T.inside.map h.kernel.toLinearMap = U.inside := by
  ext v
  obtain ⟨w,rfl⟩ := h.kernel.surjective v
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  exact h.image_iff w.val

def residue : T.Residue ≃ₗ[K] U.Residue := Submodule.Quotient.equiv _ _ _ h.inside

theorem residue_mk (w : T.kernel) :
    h.residue (T.inside.mkQ w) = U.inside.mkQ (h.kernel w) := rfl

theorem rank : Module.finrank K T.image = Module.finrank K U.image :=
  (e.ofSubmodules _ _ h.image_eq).finrank_eq

end Intertwines
end
end CharTwo.Local.Operator
