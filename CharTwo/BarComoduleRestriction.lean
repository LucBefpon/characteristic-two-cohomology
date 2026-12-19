import CharTwo.BarRepresentation
import CharTwo.BarRestrictionHomotopy

/-!
# Pullback on representations and the restriction square

For a morphism of finite group schemes we identify restriction of the
dual action with pullback of matrix coefficients. The comparison map
of normalized resolutions is equivariant for this pullback and computes
restriction of derived endomorphisms up to equivariant chain homotopy.
-/

namespace CharTwo.Bar.FiniteGroup
noncomputable section
open scoped TensorProduct
open AffineGroup Resolution

variable {K A B M : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} {J : AffineGroup K B} (f : G.Hom J)
    [Module.Finite K A]

/-- Restriction of a representation along a group scheme morphism. -/
def pullRep (X : Comodule J M) : Comodule G M := ofAction G (X.action.comp f.dual)

theorem pullRep_action (X : Comodule J M) (u : G.Dual) :
    (pullRep f X).action u = X.action (f.dual u) := by
  rw [pullRep, action_ofAction, AlgHom.comp_apply]

theorem pullRep_coact (X : Comodule J M) (m : M) :
    (pullRep f X).coact m = TensorProduct.map LinearMap.id f.pull.toLinearMap (X.coact m) := by
  apply slice_separates
  intro u
  let v := Dual.ofLin G u
  change (pullRep f X).action v m = _
  rw [pullRep_action, Comodule.action_apply]
  generalize X.coact m = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x a =>
    rw [TensorProduct.map_tmul, slice_simple, slice_simple, Hom.dual_lin]
    rfl

variable [Module.Finite K B]

attribute [local instance] dualFinite

local notation "ε" => Dual.augmentation G
local notation "θ" => Dual.augmentation J
local notation "R" => restrictI f.dual f.dual_aug

theorem pull_intertwines_iff (L : I θ →ₗ[K] I ε) :
    (pullRep f (total J)).Intertwines (total G) L ↔
      ∀ a x, L (f.dual a • x) = a • L x := by
  rw [Comodule.intertwines_iff]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro x
  rw [pullRep_action, total, total, ofModule_action, ofModule_action]
  exact eq_comm

/-- Comparison of resolutions with the original coaction restricted by
pulling matrix coefficients back along the given group morphism. -/
theorem pull_equivariant : (pullRep f (total J)).Intertwines (total G) (R) :=
  (pull_intertwines_iff f _).mpr (fun a x => restrictI_act f.dual f.dual_aug x a)

/-- The chain homotopy criterion for the derived restriction map. -/
theorem pull_ext_iff [CharP K 2] (T : chainMaps θ) (S : chainMaps ε) :
    restrictExt f.dual f.dual_aug (homotopyClass θ T) = homotopyClass ε S ↔
      ∃ L : I θ →ₗ[K] I ε, (pullRep f (total J)).Intertwines (total G) L ∧
        ∀ x, δ ε (L x) + L (δ θ x) = R (T.val x) - S.val (R x) := by
  rw [restrictExt_iff, RestrictionHomotopy]
  simp only [pull_intertwines_iff]

end
end CharTwo.Bar.FiniteGroup
