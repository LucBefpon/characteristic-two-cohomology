import CharTwo.BarTruncatedTangent
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Nakayama

/-!
# Tangent coordinates generate a height-one local algebra

The augmentation ideal is generated modulo its square by the chosen
coordinates. The two Nakayama arguments use nilpotence of individual
elements in the augmentation ideal. The ideal itself may have nonzero
products of different elements.
-/

namespace CharTwo.Truncated
noncomputable section
set_option autoImplicit false
open CharTwo.Stabilizer

variable {K H ι : Type} [Field K] [CommRing H] [Algebra K H] (ε : H →ₐ[K] K)

/-- The augmented part of a linear functional killing products of
augmented elements is a derivation. -/
theorem tangent_of_products (f : H →ₗ[K] K)
    (hf : ∀ a ∈ RingHom.ker ε, ∀ b ∈ RingHom.ker ε, f (a * b) = 0) :
    f - f 1 • ε.toLinearMap ∈ tangents ε := by
  intro x y
  have h := hf (center ε x) (center_mem ε x) (center ε y) (center_mem ε y)
  rw [center, center, sub_mul, mul_sub, mul_sub, mul_comm x (algebraMap _ _ _),
    ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def,
    Algebra.algebraMap_eq_smul_one, map_sub, map_sub, map_sub, map_smul, map_smul,
    map_smul, map_smul] at h
  simp only [smul_eq_mul] at h
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    AlgHom.toLinearMap_apply, map_mul]
  rw [sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)]
  ring

variable {x : ι → H} (hx : ∀ i, ε (x i) = 0)
    (hd : ∀ d ∈ tangents ε, (∀ i, d (x i) = 0) → d = 0)

include hx hd in
theorem span_mod_square :
    RingHom.ker ε ≤ Ideal.span (Set.range x) ⊔ RingHom.ker ε * RingHom.ker ε := by
  let I := Ideal.span (Set.range x) ⊔ RingHom.ker ε * RingHom.ker ε
  intro a ha
  by_contra hn
  obtain ⟨f, hfa, hfI⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := I.restrictScalars K) (x := a) hn inferInstance
  have hf : ∀ b ∈ I, f b = 0 := by
    intro b hb
    exact (Submodule.mem_bot K).mp (hfI ▸
      (show f b ∈ Submodule.map f (I.restrictScalars K) from ⟨b, hb, rfl⟩))
  have hu := tangent_of_products ε f (fun u hu v hv =>
    hf _ (Submodule.mem_sup_right (Ideal.mul_mem_mul hu hv)))
  have he := hd _ hu (by
    intro i
    change f (x i) - f 1 * ε (x i) = 0
    rw [hf _ (Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)), hx,
      mul_zero, sub_zero])
  have he' := DFunLike.congr_fun he a
  change f a - f 1 * ε a = 0 at he'
  rw [show ε a = 0 from ha, mul_zero, sub_zero] at he'
  exact hfa he'

variable [Module.Finite K H] (hsq : ∀ a, ε a = 0 → a ^ 2 = 0)
include hx hd hsq

theorem ideal_span : RingHom.ker ε ≤ Ideal.span (Set.range x) := by
  let := IsNoetherianRing.of_finite K H
  have hJ : RingHom.ker ε ≤ (⊥ : Ideal H).jacobson :=
    le_trans (fun a ha => show a ∈ (⊥ : Ideal H).radical from ⟨2, hsq a ha⟩)
      Ideal.radical_le_jacobson
  rw [Ideal.jacobson_bot] at hJ
  exact Submodule.le_of_le_smul_of_le_jacobson
    (IsNoetherian.noetherian _) hJ (span_mod_square ε hx hd)

/-- The same coordinates generate the entire algebra. -/
theorem generate : Algebra.adjoin K (Set.range x) = ⊤ := by
  let B := Algebra.adjoin K (Set.range x)
  let J : Ideal B := Ideal.comap B.val (RingHom.ker ε)
  let := Module.Finite.of_restrictScalars_finite K B H
  have hJ : J ≤ (⊥ : Ideal B).jacobson := by
    apply le_trans _ Ideal.radical_le_jacobson
    intro a ha
    exact ⟨2, Subtype.ext (hsq a.val ha)⟩
  rw [Ideal.jacobson_bot] at hJ
  have hgen : ∀ a ∈ RingHom.ker ε, a ∈ J • (⊤ : Submodule B H) := by
    intro a ha
    have h := ideal_span ε hx hd hsq ha
    clear ha
    change a ∈ Submodule.span H (Set.range x) at h
    have ht : ∀ b : H, b * a ∈ J • (⊤ : Submodule B H) := by
      induction h using Submodule.span_induction with
      | mem a h =>
        obtain ⟨i, rfl⟩ := h
        intro b
        rw [mul_comm]
        let c : B := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
        exact Submodule.smul_mem_smul (show c ∈ J from hx i) (Submodule.mem_top (x := b))
      | zero => intro b; rw [mul_zero]; exact Submodule.zero_mem _
      | add a a' _ _ ha ha' =>
        intro b
        rw [mul_add]
        exact Submodule.add_mem _ (ha b) (ha' b)
      | smul a b _ hb =>
        intro c
        rw [smul_eq_mul, ← mul_assoc]
        exact hb (c * a)
    simpa only [one_mul] using ht 1
  have h : (⊤ : Submodule B H) ≤ Submodule.span B {(1 : H)} := by
    apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hJ
    intro a _
    have hf : algebraMap K H (ε a) ∈ Submodule.span B {(1 : H)} :=
      Submodule.mem_span_singleton.mpr ⟨algebraMap K B (ε a), by
        rw [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply K B H]⟩
    exact Submodule.mem_sup.mpr ⟨_, hf, _, hgen _ (center_mem ε a), add_sub_cancel _ _⟩
  apply top_unique
  intro a _
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (h (Submodule.mem_top (x := a)))
  rw [Algebra.smul_def, mul_one] at hb
  rw [← hb]
  exact b.property

end

end CharTwo.Truncated
