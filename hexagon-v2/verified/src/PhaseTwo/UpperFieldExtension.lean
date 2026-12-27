import PhaseTwo.UpperFieldEigen

/-! # Scalar extension on the invariant subalgebra itself -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}

open HeightField
variable {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
    {e : R →+* S} (h : Scalar.Extends K L e)
    {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))

include he

theorem invariant_iff (v : H.Hom G) (x : R) :
    e x ∈ (v.scalarExtension L).invariants Y ↔ x ∈ v.invariants X := by
  change e x ∈ ((v.scalarExtension L).invariants Y).toSubmodule ↔
    x ∈ (v.invariants X).toSubmodule
  rw [← invariant_spaces h he v,mem_ground_extend]

def restrict (v : H.Hom G) : v.invariants X →+* (v.scalarExtension L).invariants Y :=
  (e.comp (v.invariants X).val.toRingHom).codRestrict _ fun x =>
    (invariant_iff h he v x.val).mpr x.property

theorem restrict_val (v : H.Hom G) (x : v.invariants X) :
    (restrict h he v x).val = e x.val := rfl

theorem extends_restrict (v : H.Hom G) : Scalar.Extends K L (restrict h he v) := by
  apply h.subalgebra (j := restrict h he v) (v.invariants X).val ((v.scalarExtension L).invariants Y).val
    Subtype.val_injective Subtype.val_injective (restrict_val h he v)
  intro u y
  have hy : y.val ∈ extendSpace h (v.invariants X).toSubmodule := by
    rw [invariant_spaces h he v]
    exact y.property
  exact ⟨⟨h.part u y.val,(mem_extendSpace h _ _).mp hy u⟩,rfl⟩

theorem tensor_restrict (v : H.Hom G) (a : L) (x : v.invariants X) :
    ((extends_restrict h he v).equiv (a ⊗ₜ[K] x)).val = a • e x.val := by
  rw [Scalar.Extends.equiv_tmul]
  rfl

end PhaseTwo.UpperField
