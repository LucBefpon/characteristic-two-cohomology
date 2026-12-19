import CharTwo.SymbolConnectedEigen

/-!
# Centrality in a simple regular representation

A central element in the image of a normal subgroup has commuting
conjugates. A simultaneous eigenvector then generates an orbit in
one eigenspace. The same conclusion holds for an element commuting
up to scalars with the whole group.
-/
namespace CharTwo
open Symbol Module.End
open scoped commutatorElement
noncomputable section
set_option autoImplicit false

variable {K A V H : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Group H]

namespace Symbol

def ScalarAction (π : Action K H V) (x : H) : Prop :=
  ∃ c : K, ∀ v, π x v = c • v

theorem action_nonzero (π : Action K H V) {v : V} (hv : v ≠ 0) (g : H) : π g v ≠ 0 := by
  intro he
  apply hv
  have hh := congrArg (π g⁻¹) he
  rwa [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at hh

theorem ScalarAction.swap {π : Action K H V} {x y : H} (h : ScalarAction π ⁅x,y⁆) :
    ∃ c : K, ∀ v, π x (π y v) = c • π y (π x v) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun v => ?_⟩
  rw [← hc,← mul_apply_eq_comp,← mul_apply_eq_comp,← mul_apply_eq_comp,
    ← map_mul,← map_mul,← map_mul,commutatorElement_def]
  simp only [mul_assoc,inv_mul_cancel,mul_one]

theorem conjugate_commute {π : Action K H V} {x y : H} (b : H)
    (h : Commute (π x) (π (b⁻¹*y*b))) : Commute (π (b*x*b⁻¹)) (π y) := by
  have he := congrArg (fun T : Module.End K V => π b * T * π b⁻¹) h.eq
  simp only [← map_mul,mul_assoc,mul_inv_cancel_left,
    mul_inv_cancel,mul_one] at he
  change _ * _ = _ * _
  rw [← map_mul,← map_mul]
  simpa only [mul_assoc] using he

end Symbol

namespace AffineGroup
variable [Algebra.FiniteType K A] [Module.Finite K V] [Nontrivial V] {G : AffineGroup K A}
    {B : Subgroup (G.Point K)} {π : Action K B V} {x : B}
    (hc : G.Connected (B : Set (G.Point K))) (reg : RegularOn π) (hs : SimpleAction π)
include hc reg hs

theorem scalar_of_orbit {v : V} (hv : v ≠ 0) (h : ∀ b : B, ∃ c : K, π x (π b v) = c • π b v) :
    ScalarAction π x := by
  obtain ⟨c,he⟩ := hc.eigenvalue (reg v) (action_nonzero π hv) (π x) h
  have ht := hs.span hv ((π x).eigenspace c) (fun b => mem_eigenspace_iff.mpr (he b))
  exact ⟨c,fun y => mem_eigenspace_iff.mp (by rw [ht];exact Submodule.mem_top)⟩

variable [IsAlgClosed K]

theorem scalar_of_central {N : Subgroup B} [N.Normal] (hx : x ∈ N)
    (h : ∀ y ∈ N, Commute (π x) (π y)) : ScalarAction π x := by
  let f (b : B) := π (b*x*b⁻¹)
  have hf (b c : B) : Commute (f b) (f c) := by
    apply conjugate_commute
    apply h
    have h' := Subgroup.Normal.conj_mem _ (Subgroup.Normal.conj_mem _ hx c) b⁻¹
    rwa [inv_inv] at h'
  obtain ⟨v,hv,he⟩ := simultaneous f hf
  apply scalar_of_orbit hc reg hs hv
  intro b
  obtain ⟨c,hc⟩ := he b⁻¹
  change π (b⁻¹*x*b⁻¹⁻¹) v = _ at hc
  rw [inv_inv] at hc
  refine ⟨c,?_⟩
  rw [← map_smul,← hc,← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
    ← mul_assoc b,mul_inv_cancel_left]

theorem scalar_of_projective_central (h : ∀ b, ScalarAction π ⁅x,b⁆) : ScalarAction π x := by
  obtain ⟨v,c,hv,he⟩ := eigenvector (π x)
  apply scalar_of_orbit hc reg hs hv
  intro b
  obtain ⟨k,hk⟩ := (h b).swap
  exact ⟨k*c,by rw [hk,he,map_smul,mul_smul]⟩

end AffineGroup
end
end CharTwo
