import PhaseTwo.ManuscriptEarlyKoszulProduct
import PhaseTwo.ManuscriptEarlyKoszulNext

/-! # Linearity across a union of coordinate ideals -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

variable {L M N P : Parts R B}

theorem union_linear (hl : Linear L n r) (hm : Linear M n r)
    (hi : ∀ j < n, Linear N j (r+1)) (hP : ∀ a, P a = L a ⊔ M a)
    (hN : ∀ a, N a = L a ⊓ M a) : Linear P n r := by
  let H (j : Bool) := cond j L M
  let V := prod H
  let p : (Bool → B) →ₗ[A] B := (LinearMap.proj true : (Bool → B) →ₗ[A] B) + (LinearMap.proj false : (Bool → B) →ₗ[A] B)
  let t : (Bool → B) →ₗ[A] B := LinearMap.proj true
  let q : B →ₗ[A] (Bool → B) := LinearMap.pi (fun j : Bool =>
    cond j (LinearMap.id : B →ₗ[A] B) (-LinearMap.id))
  have hp : Onto V P p := by
    constructor
    · intro a x hx
      rw [hP]
      exact Submodule.mem_sup.mpr ⟨x true,hx true trivial,x false,hx false trivial,rfl⟩
    · intro a y hy
      rw [hP] at hy
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
      refine ⟨fun j => cond j u v,(prod_mem H).mpr ?_,rfl⟩
      intro j
      cases j
      · exact hv
      · exact hu
  have hq : Maps N (kpart V p) q := by
    intro a y hy
    rw [hN] at hy
    refine kpart_iff.mpr ⟨(prod_mem H).mpr ?_,show y+(-y)=0 from add_neg_cancel y⟩
    intro j
    cases j
    · exact Submodule.neg_mem _ hy.2
    · exact hy.1
  have ht : Maps (kpart V p) N t := by
    intro a x hx
    obtain ⟨hv,hz⟩ := kpart_iff.mp hx
    have h : x true = -x false := eq_neg_of_add_eq_zero_left hz
    rw [hN]
    exact ⟨hv true trivial,show x true ∈ M a from by rw [h];exact Submodule.neg_mem _ (hv false trivial)⟩
  have hV : Linear V n r := prod_linear H (fun j => by cases j;exact hm;exact hl)
  apply hp.up hV
  intro j hj
  refine (hi j hj).retract hq ht ?_
  intro a x hx
  have hz : x true + x false = 0 := hx.2
  funext b
  cases b
  · exact (neg_eq_of_add_eq_zero_right hz)
  · rfl

end
end PhaseTwo.Manuscript.Koszul
