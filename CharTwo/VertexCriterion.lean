import CharTwo.VertexSectionNormalize

/-!
# A parameter quotient criterion for the punctured cone

A homogeneous system of parameters is constructed independently of
the regularity and socle calculations. The remaining algebraic condition
is isolated as an assertion about ordinary parameter quotients.
-/

noncomputable section
namespace CharTwo.Vertex

open Regular
set_option autoImplicit false

variable {σ ι K : Type} [Field K] [CharP K 2] [DecidableEq ι]
    {D : Differential K (Poly ι K)}

/-- Every quadratic homogeneous system of parameters on the indicated
ring is regular, and its quotient has no socle above the parameter count.
This is the part of the graded Cohen–Macaulay and canonical-module input
used by the algebraic proof of the higher-column bound. -/
def RegularSocle (D : Differential K (Poly ι K)) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] [Nontrivial σ] (r : σ → ↥(Puncture D)),
    QuadraticSystem K r (SectionHom D) →
    Chain r ∅ ∧ SocleBound r (SectionHom D)

variable [Fintype ι]

/-- One system with the regularity and socle properties suffices. -/
theorem high_of_system [Module.Finite D.H ↥(Puncture D)] [Fintype σ] [DecidableEq σ]
    (h : Quadratic D) (hn : NoNegative D) {r : σ → ↥(Puncture D)}
    (hp : QuadraticSystem K r (SectionHom D)) (hr : Chain r ∅)
    (hs : SocleBound r (SectionHom D)) : HighColumns D := by
  let := hp.finite_residue
  exact high_of_any_regular h hn hp.degree hr
    ((sectionGrading h hn).top_of_socle hp.degree hs)

/-- This version constructs the system using the cone, and uses the
regularity and socle condition only for the constructed family. -/
theorem high_of_regular_socle [IsAlgClosed K] [IsDomain D.Cone] (h : Quadratic D)
    (hd : TwoDirections D)
    (hl : ∀ (x : ι → K) (hx : ZeroOf D x), x ≠ 0 → IsReduced (PointLocal hx))
    (hs : RegularSocle D) : HighColumns D := by
  classical
  obtain ⟨hf,hdom⟩ := sections_of_local h hd hl
  obtain ⟨σ,hσ,hn,r,hp⟩ := section_system h hd hl
  obtain ⟨hr,hb⟩ := hs σ r hp
  exact high_of_system h (noNegative_of_finite h) hp hr hb

end CharTwo.Vertex
