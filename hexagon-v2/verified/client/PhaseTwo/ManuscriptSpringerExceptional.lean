import PhaseTwo.ManuscriptSpringerDense

/-!
# The critical locus in the complement of the simple walls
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

open MvPolynomial

namespace Cells
variable (c : Cells p G ι)

/-- Closure of the exceptional locus away from the simple walls. -/
def exceptional (χ : Fin r → A) : Ideal (MvPolynomial (ι ⊕ ι) K) :=
  ⨅ t : {t : ι ⊕ ι → K // MvPolynomial.aeval t c.boundary ≠ 0 ∧
      ¬FullRank χ (atPoint (product c.l c.u) t).eval},
    RingHom.ker (MvPolynomial.aeval (R := K) t.val)

theorem no_boundary (a : MvPolynomial (ι ⊕ ι) K) (h : c.boundary*a ∈ c.exceptional χ) :
    a ∈ c.exceptional χ := by
  rw [exceptional,Submodule.mem_iInf] at h ⊢
  intro t
  have hh := RingHom.mem_ker.mp (h t)
  rw [map_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left t.property.1

theorem determinant (D : Fin r → Derivation K A A) :
    (product c.l c.u).eval (Jacobian χ D).det ∈ c.exceptional χ := by
  rw [exceptional,Submodule.mem_iInf]
  intro t
  apply RingHom.mem_ker.mpr
  by_contra h
  exact t.property.2 (nonsingular D h)

variable [Fintype ι] [Fintype σ] [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]
    [Fact p.Prime] [CharP K p] [IsDomain (Coord p G)]

theorem no_divisor {x : G.Point K} (d : Parameters c x σ) (hs : G.Smooth)
    (he : Ideal.span (Set.range χ) = traceIdeal G)
    (hl : r + Fintype.card (ι ⊕ ι) ≤ Module.finrank K G.lie)
    (hx : Power p x) (hd : Incidence.Dense p x)
    (hr : ∃ y : G.Point K, Power p y ∧ FullRank χ y.eval)
    (P : Ideal (MvPolynomial (ι ⊕ ι) K)) (hp : P.IsPrime) (hj : c.exceptional χ ≤ P) :
    ¬ P.IsPrincipal := by
  have e : Equations p G (Ideal.span (Set.range χ)) := by rw [he]; exact trace_equations _ _
  have hi := d.injective hs e hl hd
  refine residual hi d.positive c.boundary_ne (d.descends hi) (c.exceptional χ)
    (c.no_boundary (χ := χ)) ?_ P hp hj
  intro y hy
  let t := y ∘ X
  have ht : y = MvPolynomial.aeval t := MvPolynomial.aeval_unique y
  rw [ht] at hy ⊢
  have hn : MvPolynomial.aeval (d.coordinates t) c.boundary ≠ 0 := by
    rw [← d.evaluation]
    exact hy
  obtain ⟨g,hg⟩ := d.image t ((c.eval_boundary _).mp hn)
  have hf := full_conj he hx.trace (full_dense he hx hd hr) g
  obtain ⟨D,hD⟩ := invertible_jacobian G hf
  exact ⟨_,c.determinant D,by rw [d.pullback,hg,hD]; exact one_ne_zero⟩

end Cells

end
end PhaseTwo.ManuscriptSpringer
