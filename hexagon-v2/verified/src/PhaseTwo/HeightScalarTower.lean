import PhaseTwo.HeightUniversal
import CharTwo.BarGradedRestrict

/-! # Composition of the scalar-extension comparisons for algebra actions -/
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
  [CommRing U] [Algebra E U] {i : S →+* U} (q : Scalar.Extends L E i)

include h q

theorem compose : Scalar.Extends K E (i.comp e) := by
  let t := Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) h.equiv
  refine ⟨((cancelBaseChange K L E E R).symm.trans t).trans q.equiv,fun x => ?_⟩
  have hc := (cancelBaseChange K L E E R).symm_apply_apply
    ((1 : E) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] x))
  rw [cancelBaseChange_tmul,one_smul] at hc
  rw [AlgEquiv.trans_apply,AlgEquiv.trans_apply,hc]
  change q.equiv ((1 : E) ⊗ₜ[L] h.equiv ((1 : L) ⊗ₜ[K] x)) = _
  rw [h.equiv_one,q.equiv_one]
  rfl

theorem extend_comp (P : Submodule K R) :
    extendSpace q (extendSpace h P) = extendSpace (compose h q) P := by
  apply le_antisymm
  · apply (extend_le _ _ _).mpr
    intro x hx
    obtain ⟨s,hs⟩ := h.expand x
    rw [← hs,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [ground_scale q]
    exact Submodule.smul_mem _ _
      ((mem_ground_extend (compose h q) P _).mpr ((mem_extendSpace h P x).mp hx _))
  apply (extend_le _ _ _).mpr
  intro x hx
  exact (mem_ground_extend q _ _).mpr ((mem_ground_extend h P _).mpr hx)

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
  (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
variable {V : ((G.extendField L).extendField E).AlgebraAction U}
    (hi : ∀ y, V.ρ (i y) = q.coactionMap (L ⊗[K] A) (Y.ρ y))

theorem compose_tensor (G : AffineGroup K A) (z : R ⊗[K] A) :
    Algebra.TensorProduct.map (AlgHom.id E U) (G.towerIso L E).hom.pull
        (q.coactionMap (L ⊗[K] A) (h.coactionMap A z)) =
      (compose h q).coactionMap A z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul r a =>
    rw [h.coactionMap_tmul,q.coactionMap_tmul,Algebra.TensorProduct.map_tmul,
      G.towerIso_pull,one_smul,Scalar.Extends.coactionMap_tmul]
    rfl

include he hi in
theorem compose_action (x : R) :
    (V.alongHom (G.towerIso L E).hom).ρ (i.comp e x) =
      (compose h q).coactionMap A (X.ρ x) := by
  change Algebra.TensorProduct.map (AlgHom.id E U) (G.towerIso L E).hom.pull
    (V.ρ (i (e x))) = _
  rw [hi,he,compose_tensor]

end
end PhaseTwo.HeightField
