import PhaseTwo.HeightDescent
import PhaseTwo.ABFamilyPieces
import PhaseTwo.ABDimensionLinear

/-! # Subspace descent through a specified scalar extension of algebras -/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
  {e : R →+* S} (h : Scalar.Extends K L e)

/-- The inverse image along the ground algebra map. -/
def ground (W : Submodule L S) : Submodule K R where
  carrier := {x | e x ∈ W}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change e (x + y) ∈ W
    rw [map_add]
    exact W.add_mem hx hy
  smul_mem' := fun c x hx => by
    change e (c • x) ∈ W
    rw [ground_scale h]
    exact W.smul_mem _ hx

def extendSpace (P : Submodule K R) : Submodule L S :=
  (P.baseChange L).map h.equiv.toLinearEquiv.toLinearMap

theorem mem_extendSpace (P : Submodule K R) (x : S) :
    x ∈ extendSpace h P ↔ ∀ b : L →ₗ[K] K, h.part b x ∈ P := by
  constructor
  · rintro ⟨t,ht,rfl⟩ b
    change slice b (h.equiv.symm (h.equiv t)) ∈ P
    rw [AlgEquiv.symm_apply_apply]
    exact (ABFamily.piece_iff P t).mp ht b
  intro hx
  exact ⟨h.equiv.symm x,(ABFamily.piece_iff P _).mpr hx,h.equiv.apply_symm_apply x⟩

theorem mem_ground (W : Submodule L S) (x : R) : x ∈ ground h W ↔ e x ∈ W := Iff.rfl

theorem mem_ground_extend (P : Submodule K R) (x : R) :
    e x ∈ extendSpace h P ↔ x ∈ P := by
  rw [mem_extendSpace]
  constructor
  · intro hx
    obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
    have hm := hx b
    rwa [h.part_apply,hb,one_smul] at hm
  intro hx b
  rw [h.part_apply]
  exact P.smul_mem _ hx

theorem ground_extend (P : Submodule K R) : ground h (extendSpace h P) = P :=
  Submodule.ext fun x => mem_ground_extend h P x

theorem extend_le (P : Submodule K R) (W : Submodule L S) :
    extendSpace h P ≤ W ↔ ∀ x ∈ P, e x ∈ W := by
  constructor
  · intro hp x hx
    exact hp ((mem_ground_extend h P x).mpr hx)
  intro hp x hx
  obtain ⟨s,hs⟩ := h.expand x
  rw [← hs]
  exact W.sum_mem fun i _ => W.smul_mem _ (hp _ ((mem_extendSpace h P x).mp hx _))

theorem extends_space (W : Submodule L S)
    (hw : ∀ x ∈ W, ∀ b : L →ₗ[K] K, e (h.part b x) ∈ W) :
    extendSpace h (ground h W) = W := by
  refine le_antisymm ((extend_le h _ _).mpr (fun _ hx => hx)) fun x hx => ?_
  exact (mem_extendSpace h _ x).mpr (hw x hx)

def restrictSpace (P : Submodule K R) (W : Submodule L S) (he : extendSpace h P = W) :
    L ⊗[K] P ≃ₗ[L] W :=
  ABDimension.restrict_base h.equiv.toLinearEquiv P W he

theorem restrictSpace_tmul (P : Submodule K R) (W : Submodule L S) (he : extendSpace h P = W)
    (c : L) (x : P) : (restrictSpace h P W he (c ⊗ₜ[K] x)).val = c • e x.val :=
  h.equiv_tmul c x.val

end
end PhaseTwo.HeightField
