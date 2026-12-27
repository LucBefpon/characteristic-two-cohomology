import PhaseTwo.MultiplicityIdeals
import Mathlib.RingTheory.Noetherian.Basic

/-!
# A homogeneous element annihilated by the nilradical modulo a smaller ideal
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

variable {m : Ideal R} {I J : Ideal (Tangent m)}

theorem Graded.socle (K : Type) [Field K] [Algebra K R] [IsNoetherianRing (Tangent m)]
    (h : Graded J) (hsq : ∀ z ∈ J, z^2 = 0)
    (hne : ¬ J ≤ I) : ∃ i x, x ∈ piece K m i ∧ x ∈ J ∧ x ∉ I ∧ J ≤ colon I x := by
  let S : Set (Ideal (Tangent m)) :=
    {L | ∃ i x, x ∈ piece K m i ∧ x ∈ J ∧ x ∉ I ∧ L = colon I x}
  have hS : S.Nonempty := by
    obtain ⟨i,x,hx,hJ,hI⟩ := h.exists_piece K hne
    exact ⟨_,i,x,hx,hJ,hI,rfl⟩
  let := IsNoetherian.wf (inferInstance : IsNoetherian (Tangent m) (Tangent m))
  obtain ⟨L,⟨i,x,hx,hJ,hI,rfl⟩,hmax⟩ := wellFounded_gt.has_min S hS
  refine ⟨i,x,hx,hJ,hI,?_⟩
  by_contra hlt
  obtain ⟨j,y,hy,hyJ,hyI⟩ := h.exists_piece K hlt
  have hxy : x*y ∉ I := fun he => hyI (mem_colon.mpr he)
  have ht : colon I x < colon I (x*y) := by
    refine lt_of_le_not_ge (fun z hz => ?_) ?_
    · rw [mem_colon,mul_right_comm]
      exact I.mul_mem_right _ (mem_colon.mp hz)
    intro hle
    apply hyI
    apply hle
    rw [mem_colon,mul_assoc,← sq,hsq _ hyJ,mul_zero]
    exact I.zero_mem
  exact hmax _ ⟨i+j,x*y,mul_piece hx hy,J.mul_mem_left _ hyJ,hxy,rfl⟩ ht

end
end PhaseTwo.Multiplicity
