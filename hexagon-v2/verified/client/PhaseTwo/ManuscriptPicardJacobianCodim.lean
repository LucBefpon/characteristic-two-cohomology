import PhaseTwo.ManuscriptPicardJacobianDimension
import PhaseTwo.ManuscriptPicardTraceFibre

/-! # Normality from the codimension of the rank-deficient locus -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}
namespace Depth

variable {r : ℕ}

/-- The rank-deficient locus of the family has codimension at least two. -/
def RankCondition (K : Type) [Field K] [Algebra K A] (χ : Fin r → A) : Prop :=
  2 + ringKrullDim ((A ⧸ Ideal.span (Set.range χ)) ⧸ critical K χ) ≤
    ringKrullDim (A ⧸ Ideal.span (Set.range χ))

variable [IsAlgClosed K] [Algebra.FiniteType K A] {χ : Fin r → A}

theorem RankCondition.exists (h : RankCondition K χ)
    {n : ℕ} (hn : ringKrullDim (A ⧸ Ideal.span (Set.range χ)) = ↑n) :
    ∃ y : A ⧸ Ideal.span (Set.range χ) →ₐ[K] K, FullRank χ (y.comp (Ideal.Quotient.mkₐ K _)) := by
  by_contra he
  let W := A ⧸ Ideal.span (Set.range χ)
  have hc : critical K χ ≤ (⊥ : Ideal W).radical := by
    intro a ha
    apply (Vertex.vanishes_iff_radical K _ _).mp
    intro y _
    rw [critical,Submodule.mem_iInf] at ha
    exact ha ⟨y,fun hr => he ⟨y,hr⟩⟩
  have hd := quotient_bound hc
  rw [(AlgEquiv.quotientBot K W).toRingEquiv.ringKrullDim] at hd
  have h' : 2 + ringKrullDim W ≤ ringKrullDim W := (add_le_add_right hd _).trans h
  rw [show ringKrullDim W = _ from hn,show (2 : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) by simp,
    ←Nat.cast_add] at h'
  have : 2+n ≤ n := by exact_mod_cast h'
  omega

variable [Fact p.Prime] [CharP K p] [IsDomain (Coord p G)]

omit [IsDomain (Coord p G)] in
theorem dimension_eq (e : Equations p G (Ideal.span (Set.range χ))) :
    ringKrullDim (A ⧸ Ideal.span (Set.range χ)) = ringKrullDim (Coord p G) := by
  apply le_antisymm (quotient_bound e.radical.ge)
  exact quotient_bound (Ideal.le_radical.trans (e.radical.le.trans Ideal.le_radical))

theorem RankCondition.dimension (h : RankCondition K χ)
    (e : Equations p G (Ideal.span (Set.range χ))) :
    (r : WithBot ℕ∞) + ringKrullDim (A ⧸ Ideal.span (Set.range χ)) ≤ Module.finrank K G.lie := by
  obtain ⟨n,hn⟩ := Local.affine_dim K (Coord p G)
  obtain ⟨y,hy⟩ := h.exists ((dimension_eq e).trans hn)
  let x : G.Point K := ⟨y.comp (Ideal.Quotient.mkₐ K (Ideal.span (Set.range χ)))⟩
  have hx : Ideal.span (Set.range χ) ≤ RingHom.ker x.eval := by
    intro a ha
    change y (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  obtain ⟨z,hz⟩ := (e.support _ hx).on
  have he (i : Fin r) : restrict p G (χ i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (show χ i ∈ ideal p G by
      rw [← e.radical]
      exact Ideal.le_radical (Ideal.subset_span (Set.mem_range_self i)))
  rw [dimension_eq e]
  apply fibre_bound G (q := restrict p G) (Ideal.Quotient.mkₐ_surjective K _) z he
  change FullRank χ (point z).eval
  rw [hz]
  exact hy

theorem RankCondition.normal (h : RankCondition K χ) (hs : G.Smooth)
    (e : Equations p G (Ideal.span (Set.range χ))) :
    IsDomain (A ⧸ Ideal.span (Set.range χ)) ∧ IsIntegrallyClosed (A ⧸ Ideal.span (Set.range χ)) := by
  have hd := h.dimension e
  refine normal_equations p G hs χ e.irreducible hd ?_
  rw [Nat.cast_add,Nat.cast_ofNat,add_assoc]
  exact (add_le_add_right ((add_le_add_right (critical_bound G hs χ) _).trans h) _).trans hd

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
