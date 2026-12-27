import PhaseTwo.ManuscriptPicardConormalBound

/-!
# Numerical normality for a family of equations in a smooth group

The dimension estimates may be given in the smooth group. No presentation,
regular sequence, or local choice of defining equations for the group is needed.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace Depth

open CharTwo CharTwo.AffineGroup.OrbitRank PhaseTwo.Rep
variable {K R A V : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {n r : ℕ}

theorem LocalGenerators.quotient {q : R →ₐ[K] A} (hq : Function.Surjective q)
    (hg : LocalGenerators (RingHom.ker q) n) (χ : Fin r → A) :
    LocalGenerators (RingHom.ker ((Ideal.Quotient.mkₐ K (Ideal.span (Set.range χ))).comp q)) (n+r) := by
  choose f hf using fun i => hq (χ i)
  have he : Ideal.map q (Ideal.span (Set.range f)) = Ideal.span (Set.range χ) := by
    rw [Ideal.map_span,← Set.range_comp,show ⇑q ∘ f = χ from funext hf]
  have hk : RingHom.ker ((Ideal.Quotient.mkₐ K (Ideal.span (Set.range χ))).comp q) =
      RingHom.ker q ⊔ Ideal.span (Set.range f) := by
    rw [sup_comm,show RingHom.ker q = Ideal.comap q ⊥ from rfl,
      ←Ideal.comap_map_of_surjective q hq,he]
    ext a
    change Ideal.Quotient.mk _ (q a) = 0 ↔ _
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [hk]
  intro M hm hi
  exact (hg M hm (le_trans le_sup_left hi)).sup (conormal_span M f)

theorem add_bound {t : ℕ} {d : WithBot ℕ∞} (ht : t ≤ n)
    (h : (r : WithBot ℕ∞) + d ≤ (t : WithBot ℕ∞)) :
    ((n-t+r : ℕ) : WithBot ℕ∞) + d ≤ (n : WithBot ℕ∞) := by
  rw [Nat.cast_add,add_assoc]
  refine le_trans (add_le_add_right h _) ?_
  rw [←Nat.cast_add,Nat.sub_add_cancel ht]

theorem normal_equations [IsAlgClosed K] [Algebra.FiniteType K A]
    (p : ℕ) [Fact p.Prime] [CharP K p] (G : AffineGroup K A) (hs : InfSmooth K A)
    (χ : Fin r → A) (h : OneComponent (A ⧸ Ideal.span (Set.range χ)))
    (hd : (r : WithBot ℕ∞) + ringKrullDim (A ⧸ Ideal.span (Set.range χ)) ≤ Module.finrank K G.lie)
    (hb : ((r+2 : ℕ) : WithBot ℕ∞) +
      ringKrullDim ((A ⧸ Ideal.span (Set.range χ)) ⧸ bad K (A ⧸ Ideal.span (Set.range χ))) ≤
        Module.finrank K G.lie) :
    IsDomain (A ⧸ Ideal.span (Set.range χ)) ∧ IsIntegrallyClosed (A ⧸ Ideal.span (Set.range χ)) := by
  obtain ⟨n,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K A)
  obtain ⟨ht,hg⟩ := group_equations hq G hs
  refine normal p ((Ideal.Quotient.mkₐ_surjective K _).comp hq) h (hg.quotient hq χ)
    (add_bound ht hd) ?_
  rw [Nat.add_assoc]
  exact add_bound ht hb

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
