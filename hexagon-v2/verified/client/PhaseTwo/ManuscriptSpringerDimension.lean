import PhaseTwo.ManuscriptPicardJacobianFormula

/-!
# The dimension lower bound for a fibre with finitely many equations
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

variable [IsAlgClosed K] [Algebra.FiniteType K A]

/-- Local generation rules out one further unit of codimension. -/
theorem not_excess (q : MvPolynomial (Fin n) K →ₐ[K] B) (hq : Function.Surjective q)
    [Nontrivial B] (hg : LocalGenerators (RingHom.ker q) r) :
    ¬ ((r+1 : ℕ) : WithBot ℕ∞) + ringKrullDim B ≤ n := by
  intro hd
  have hc : Codim (RingHom.ker q) (r+1) := by
    apply codim_of_dimension
    rw [(Ideal.quotientKerAlgEquivOfSurjective hq).toRingEquiv.ringKrullDim,Fintype.card_fin]
    exact hd
  have h : (1 : MvPolynomial (Fin n) K) ∈ RingHom.ker q :=
    membership_local K hc.weaken hg hc ((le_ann _ _).trans Ideal.le_radical)
  exact one_ne_zero ((map_one q).symm.trans (RingHom.mem_ker.mp h))

variable [Fact p.Prime] [CharP K p] [IsDomain (Coord p G)]

theorem lower (hs : G.Smooth) (e : Equations p G (Ideal.span (Set.range χ)))
    (he : r + n ≤ Module.finrank K G.lie) : (n : WithBot ℕ∞) ≤ ringKrullDim (Coord p G) := by
  obtain ⟨m,hm⟩ := Local.affine_dim K (Coord p G)
  rw [hm]
  apply Nat.cast_le.mpr
  by_contra! hh
  obtain ⟨s,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K A)
  obtain ⟨ht,hg⟩ := group_equations hq G hs
  let := e.irreducible.1
  apply not_excess ((Ideal.Quotient.mkₐ K (Ideal.span (Set.range χ))).comp q)
    ((Ideal.Quotient.mkₐ_surjective K _).comp hq) (hg.quotient hq χ)
  rw [dimension_eq e,hm,← Nat.cast_add]
  exact Nat.cast_le.mpr (by omega)

end
end PhaseTwo.ManuscriptSpringer
