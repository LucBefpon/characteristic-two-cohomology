import PhaseTwo.ResidualReductive

/-!
# A central product split by an involution on geometric points

The automorphism fixes the residual subgroup and inverts the central
torus. Products of opposite translates of a homogeneous function descend
to the quotient and restrict to its square on the fixed group.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.Lattice
variable [CharP K 2] [IsAlgClosed K] {r : ℕ} {T : G.Torus r} {θ : G.Hom G}

structure Factors (H : Subgroup (G.Point K)) (T : G.Torus r) (θ : G.Hom G) : Prop where
  central : T.τ.range ≤ Subgroup.center (G.Point K)
  fixed : ∀ m ∈ H, θ.point m = m
  inverse : ∀ t ∈ T.τ.range, θ.point t = t⁻¹
  product : ∀ g : G.Point K, ∃ m ∈ H, ∃ t ∈ T.τ.range, g = m*t

def fixed (θ : G.Hom G) : Subgroup (G.Point K) :=
  { carrier := {x | θ.point x = x}
    one_mem' := map_one _
    mul_mem' := fun hx hy => by rw [Set.mem_ofPred_eq,map_mul,hx,hy]
    inv_mem' := fun hx => by rw [Set.mem_ofPred_eq,map_inv,hx] }

omit [CharP K 2] in
theorem factors_of_norm (hc : T.τ.range ≤ Subgroup.center (G.Point K))
    (hi : ∀ t ∈ T.τ.range, θ.point t = t⁻¹) (hn : ∀ g : G.Point K, (θ.point g)⁻¹*g ∈ T.τ.range) :
    Factors (fixed θ) T θ := by
  refine ⟨hc,fun _ h => h,hi,?_⟩
  intro g
  obtain ⟨t,ht,he⟩ := T.pow_surjective (M := 2) (by decide) (hn g)
  refine ⟨g*t⁻¹,?_,t,ht,by rw [inv_mul_cancel_right]⟩
  change θ.point (g*t⁻¹) = _
  rw [map_mul,map_inv,hi t ht,inv_inv]
  have hg : g = θ.point g * t^2 := by rw [he,mul_inv_cancel_left]
  exact (show g*t⁻¹ = θ.point g*t by
    conv_lhs => rw [hg,sq]
    group).symm

namespace Factors
variable (h : Factors H T θ)
include h

omit [IsAlgClosed K] [CharP K 2] in
theorem injective (s : G.separating) :
    Function.Injective ((Hull.π H).comp (G.rightInvariants T.τ.range).val) := by
  intro a b e
  apply Subtype.ext
  apply s
  intro x
  obtain ⟨m,hm,t,ht,rfl⟩ := h.product x
  rw [(invariant_iff s _).mp a.property t ht,(invariant_iff s _).mp b.property t ht]
  exact congrArg (Hull.member H hm).eval e

omit [IsAlgClosed K] [CharP K 2] in
theorem opposite (s : G.separating) {i : Lattice r} {a : A} (ha : Weight T i a) :
    Weight T (-i) (θ.pull a) := by
  intro t
  apply s
  intro x
  rw [translate,← Hom.point_eval,map_mul,h.inverse _ ⟨t,rfl⟩,← map_inv,← translate,ha t⁻¹,
    character_inv,map_smul,character_neg,map_smul,Hom.point_eval]

omit [IsAlgClosed K] [CharP K 2] in
theorem restriction (a : A) : Hull.π H (θ.pull a) = Hull.π H a := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change ∀ x ∈ H, x.eval (θ.pull a - a) = 0
  intro x hx
  rw [map_sub,← Hom.point_eval,h.fixed x hx,sub_self]

theorem squares (s : G.separating) :
    Local.Squares ((Hull.π H).comp (G.rightInvariants T.τ.range).val).toRingHom := by
  let := (Hull.scheme H).ε.toRingHom.domain_nontrivial
  let : CharP (Hull.Coord H) 2 := charP_of_injective_algebraMap (algebraMap K (Hull.Coord H)).injective 2
  intro b
  obtain ⟨a,rfl⟩ := (Ideal.Quotient.mkₐ_surjective K (Hull.ideal H)) b
  let f := (split T).proj
  let g (i) : G.rightInvariants T.τ.range :=
    ⟨f i a * θ.pull (f i a),(weight_component T i a).cancel (h.opposite s (weight_component T i a))⟩
  refine ⟨∑ i ∈ (split T).support a, g i,?_⟩
  change ((Hull.π H).comp (G.rightInvariants T.τ.range).val) _ = frobenius (Hull.Coord H) 2 (Hull.π H a)
  conv_rhs => rw [← (split T).sum_proj a,map_sum,map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Hull.π H (f i a * θ.pull (f i a)) = (Hull.π H (f i a)) ^ 2
  rw [map_mul,h.restriction,sq]

omit [IsAlgClosed K] [CharP K 2] in
theorem subgroup (hG : NoUnipotent G) : NoUnipotent (Hull.scheme H) := by
  apply no_unipotent_of_subgroup hG (Hull.embed H) (Hull.point_inj H)
  intro g
  obtain ⟨m,hm,t,ht,e⟩ := h.product g
  exact ⟨Hull.member H hm,t,h.central ht,by rw [e,Hull.embed,Hull.incl_member]⟩
end Factors

end
end PhaseTwo.Residual
