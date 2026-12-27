import PhaseTwo.HeightTowerAction
import PhaseTwo.HeightGround

/-! # Rational stability along the tower -/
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
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
  (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
variable {Z : (G.extendField E).AlgebraAction U}
  (hf : ∀ x, Z.ρ (f x) = k.coactionMap A (X.ρ x))

theorem stable_test (E : Type) [Field E] [Algebra L E] (W : Submodule L S)
    (hw : ∀ v, ∀ x ∈ W, Y.rep.action v x ∈ W) (g : (G.extendField L).Point E)
    {z : E ⊗[L] S} (hz : z ∈ W.baseChange E) : Y.rep.onTest E g z ∈ W.baseChange E := by
  obtain ⟨V,hV⟩ := Representation.induce Y.rep W.subtype W.subtype_injective
    (fun v x => by rw [Submodule.range_subtype]; exact hw v x x.property)
  obtain ⟨x,rfl⟩ := hz
  exact ⟨V.onTest E g x,((Representation.intertwines_test _ _ _).mp hV E g x).symm⟩

theorem compare_subspace (W : Submodule L S) (z : E ⊗[L] S) :
    compare h k z ∈ extendSpace (intermediate_extends h k) W ↔ z ∈ W.baseChange E := by
  rw [mem_extendSpace,ABFamily.piece_iff]
  exact forall_congr' fun b => by rw [intermediate_coeff]

include he hf in
theorem tower_stable (W : Submodule L S) (hw : ∀ v, ∀ x ∈ W, Y.rep.action v x ∈ W)
    (p : (G.extendField E).Point E) {x : U} (hx : x ∈ extendSpace (intermediate_extends h k) W) :
    Z.rep.onPoints p x ∈ extendSpace (intermediate_extends h k) W := by
  obtain ⟨z,rfl⟩ := (compare h k).surjective x
  rw [← compare_action h k he hf,compare_subspace]
  exact stable_test E W hw _ ((compare_subspace h k W z).mp hx)

end
end PhaseTwo.HeightField
