import PhaseTwo.HeightSubspace

/-! # The scalar comparison along a tower, for arbitrary specified algebra models -/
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

variable {E U : Type} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
  [CommRing U] [Algebra E U] {f : R →+* U} (k : Scalar.Extends K E f)

def compare : E ⊗[L] S ≃ₐ[E] U :=
  ((Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) h.equiv.symm).trans
    (cancelBaseChange K L E E R)).trans k.equiv

theorem compare_ground (c : E) (x : R) :
    compare h k (c ⊗ₜ[L] e x) = c • f x := by
  rw [← h.equiv_one]
  change k.equiv (cancelBaseChange K L E E R
    (c ⊗ₜ[L] h.equiv.symm (h.equiv (1 ⊗ₜ[K] x)))) = _
  rw [AlgEquiv.symm_apply_apply,cancelBaseChange_tmul,one_smul,k.equiv_tmul]

def intermediate : S →+* U :=
  (compare h k).toRingHom.comp
    (includeRight (R := L) (A := E) (B := S)).toRingHom

theorem intermediate_ground (x : R) : intermediate h k (e x) = f x := by
  change compare h k ((1 : E) ⊗ₜ[L] e x) = f x
  rw [compare_ground,one_smul]

theorem intermediate_extends : Scalar.Extends L E (intermediate h k) :=
  ⟨compare h k,fun _ => rfl⟩

theorem compare_tmul (c : E) (x : S) :
    compare h k (c ⊗ₜ[L] x) = c • intermediate h k x := by
  rw [← Scalar.smul_one,map_smul]
  rfl

theorem extend_tower (P : Submodule K R) :
    extendSpace (intermediate_extends h k) (extendSpace h P) = extendSpace k P := by
  apply le_antisymm
  · apply (extend_le _ _ _).mpr
    intro x hx
    obtain ⟨s,hs⟩ := h.expand x
    rw [← hs,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [ground_scale (intermediate_extends h k),intermediate_ground]
    exact Submodule.smul_mem _ _
      ((mem_ground_extend k P _).mpr ((mem_extendSpace h P x).mp hx _))
  apply (extend_le _ _ _).mpr
  intro x hx
  rw [← intermediate_ground h k]
  exact (mem_ground_extend (intermediate_extends h k) _ _).mpr
    ((mem_ground_extend h P _).mpr hx)

theorem intermediate_coeff (b : E →ₗ[L] L) (z : E ⊗[L] S) :
    (intermediate_extends h k).part b (compare h k z) = slice b z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x => rw [compare_tmul,Scalar.Extends.part_smul,slice_tmul]

end
end PhaseTwo.HeightField
