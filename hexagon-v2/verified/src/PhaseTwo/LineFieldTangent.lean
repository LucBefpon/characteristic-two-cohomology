import PhaseTwo.LineFieldCompare

/-! # The unit tangent and the derivative, also over finite fields -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem line_counit (K : Type) [Field K] (p : K[X]) :
    p.coeff 0 = (additiveLine K).ε p := by
  have h := congrArg (fun t : (additiveLine K).Point K => t.eval p)
    (linePoint_zero (K := K) (R := K))
  rw [Point.one_eval,Algebra.algebraMap_self_apply] at h
  exact (coeff_zero_eq_eval_zero _).trans h

def unit (K : Type) [Field K] : (additiveLine K).lie :=
  ⟨Dual.ofLin (additiveLine K) (lcoeff K 1), (mem_lie _).mpr fun a b => by
    change (a * b).coeff 1 = (additiveLine K).ε a * b.coeff 1 +
      (additiveLine K).ε b * a.coeff 1
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_succ,
      show Finset.antidiagonal 0 = {(0,0)} from rfl,Finset.sum_singleton,
      line_counit,line_counit]
    ring⟩

theorem unit_eval (K : Type) [Field K] (p : K[X]) : (unit K).val.lin p = p.coeff 1 := rfl

theorem unit_infinite (K : Type) [Field K] [CharP K 2] [Infinite K] :
    unit K = (lineArc K).tangent :=
  Subtype.ext (Dual.ext fun p => (lineArc_unit p).symm)

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open SquarePair
variable (red : G.Reductive) (x : Null G)
variable {φ : (additiveLine K).Hom G}

theorem derivative_closed [IsAlgClosed K] (h : Canonical red x φ) :
    φ.tangent (unit K) = x.val := by
  obtain ⟨ψ,hd,hψ⟩ := Rep.canonical_integrates red x
  rw [unit_infinite,unique red x h ((canonical_closed_iff red x ψ).mpr hψ)]
  exact hd

theorem linear_term (h : Canonical red x φ) (a : A) :
    (φ.pull a).coeff 1 = x.val.val.lin a := by
  let L := AlgebraicClosure K
  obtain ⟨ψ,hψ,_⟩ := canonical_closed (red.extendField L) (extendNull red L x)
  apply (algebraMap K L).injective
  rw [← coeff_map,compare_pull red x L hψ h,← extendNull_vector red L,
    ← derivative_closed _ _ hψ,Hom.tangent_apply,unit_eval]

theorem derivative (h : Canonical red x φ) : φ.tangent (unit K) = x.val := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [Hom.tangent_apply,unit_eval,linear_term red x h]

end
end PhaseTwo.LineField
