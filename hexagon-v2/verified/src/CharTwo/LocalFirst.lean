import CharTwo.LocalSubstitution

/-!
# Identification of the first page

In paired coordinates the first cohomology algebra is a polynomial
algebra on the variables uᵢ² and zⱼ. Restriction to v = 0 detects the
classes. Both statements hold in the polynomial ring over the original
field.
-/

namespace CharTwo.Local.Pairs.Paired
noncomputable section
open MvPolynomial

variable {I J K : Type} [Field K] [CharP K 2]
    {P : Split (Slots I J) K} (h : Paired P)

def cycleMap : Rep I J K →ₐ[K] P.first.cycles :=
  embed.codRestrict _ (fun p => d_embed h p)

theorem cycleMap_val (p : Rep I J K) : (h.cycleMap p).val = embed p := rfl

/-- Normal representatives define a homomorphism to the first page. -/
def firstMap : Rep I J K →ₐ[K] P.E₁ := P.cls₁.comp h.cycleMap

theorem firstMap_apply (p : Rep I J K) : h.firstMap p = P.cls₁ (h.cycleMap p) := rfl

/-- Restriction to v = 0 factors through linear cohomology. -/
def detect : P.E₁ →ₐ[K] Rep I J K :=
  (P.first.descend restrict (restrict_d h)).comp P.firstEquiv.symm.toAlgHom

omit [CharP K 2] in
theorem detect_cls (x : P.first.cycles) : h.detect (P.cls₁ x) = restrict x.val := rfl

theorem detect_firstMap (p : Rep I J K) : h.detect (h.firstMap p) = double I (Q J K) p :=
  restrict_embed p

theorem firstMap_injective : Function.Injective h.firstMap := by
  intro p q he
  apply double_injective
  rw [← h.detect_firstMap, ← h.detect_firstMap, he]

variable [Finite I]

theorem firstMap_surjective : Function.Surjective h.firstMap := by
  intro x
  obtain ⟨y, rfl⟩ := P.cls₁_surjective x
  obtain ⟨w, hw, he⟩ := normalize h y
  obtain ⟨p, hp⟩ := normal_in_range hw
  exact ⟨p, (congrArg P.cls₁ (show h.cycleMap p = w from Subtype.ext hp)).trans he.symm⟩

def firstEquiv : Rep I J K ≃ₐ[K] P.E₁ :=
  AlgEquiv.ofBijective h.firstMap ⟨h.firstMap_injective, h.firstMap_surjective⟩

theorem firstEquiv_apply (p : Rep I J K) : h.firstEquiv p = P.cls₁ (h.cycleMap p) := rfl

theorem detect_injective : Function.Injective h.detect := by
  intro x y hx
  obtain ⟨p, rfl⟩ := h.firstMap_surjective x
  obtain ⟨q, rfl⟩ := h.firstMap_surjective y
  rw [h.detect_firstMap, h.detect_firstMap] at hx
  exact congrArg h.firstMap (double_injective hx)

include h in
theorem first_class_iff (x y : P.first.cycles) :
    P.cls₁ x = P.cls₁ y ↔ restrict x.val = restrict y.val := by
  rw [← h.detect_injective.eq_iff, h.detect_cls, h.detect_cls]

end
end CharTwo.Local.Pairs.Paired
