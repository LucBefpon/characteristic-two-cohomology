import PhaseTwo.HeightSubspace

/-! # Rational submodules and ground-field coefficients -/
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
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
  (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))


def upperDual (L : Type) [Field L] [Algebra K L] (v : G.Dual) : (G.extendField L).Dual :=
  Dual.ofLin _ (LinearMap.liftBaseChange L ((Algebra.linearMap K L).comp v.lin))

theorem upperDual_apply (v : G.Dual) (a : A) :
    (upperDual L v).lin ((1 : L) ⊗ₜ[K] a) = algebraMap K L (v.lin a) := by
  rw [upperDual,Dual.lin_ofLin,LinearMap.liftBaseChange_tmul,one_smul]
  rfl

include he

theorem upper_action (v : G.Dual) (x : R) :
    Y.rep.action (upperDual L v) (e x) = e (X.rep.action v x) := by
  change Bar.FiniteGroup.slice (upperDual L v).lin (Y.ρ (e x)) =
    e (Bar.FiniteGroup.slice v.lin (X.ρ x))
  rw [he]
  generalize X.ρ x = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul r a =>
    rw [h.coactionMap_tmul,Bar.FiniteGroup.slice_simple,Bar.FiniteGroup.slice_simple,
      upperDual_apply,ground_scale h]

theorem ground_stable {W : Submodule L S}
    (hw : ∀ v, ∀ x ∈ W, Y.rep.action v x ∈ W) :
    ∀ v, ∀ x ∈ ground h W, X.rep.action v x ∈ ground h W := by
  intro v x hx
  rw [mem_ground,← upper_action h he]
  exact hw _ (e x) hx

theorem extended_stable {P : Submodule K R}
    (hp : ∀ v, ∀ x ∈ P, X.rep.action v x ∈ P) :
    ∀ v, ∀ x ∈ extendSpace h P, Y.rep.action v x ∈ extendSpace h P := by
  intro v x hx
  obtain ⟨s,hs⟩ := h.expand x
  rw [← hs,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ((mem_extendSpace h _ _).mpr fun b => ?_)
  change h.part b (Bar.FiniteGroup.slice v.lin (Y.ρ (e _))) ∈ P
  rw [he,h.coactionMap_part G]
  exact hp _ _ ((mem_extendSpace h P x).mp hx _)

end
end PhaseTwo.HeightField
