import CharTwo.FamilyStrict
import CharTwo.DerivedEvaluation

/-!
# Polynomial cocycles lift to fixed regular functions

No split form or algebraic closure hypothesis is required. The symbol
map on the tangent cone comes from Theorem A. We then use its effect
on boundaries to lift the chosen polynomial exactly.
-/
namespace CharTwo.AffineGroup.Reductive
noncomputable section
open Symbol Frontier.Tate
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} (h : G.Reductive)


def adicSymbols [CharP A 2] : Symbol.Comparison K G.inversionTangent where
  equiv := h.symbols.equiv.trans (G.adicCupIso h.smooth).symm
  formula q a ha := by
    change (G.adicCupIso h.smooth).symm (h.symbols.equiv _) = _
    rw [h.symbols.formula q a ha,← G.initialClass_adic h.smooth a ha]
    exact (G.adicCupIso h.smooth).symm_apply_apply _

theorem lift_polynomial {q : ℕ} {p : G.Q} (hp : p.IsHomogeneous q) (hd : G.polyD.d p = 0) :
    ∃ (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q), G.initial h.smooth a.val ha = p := by
  let := G.coordinate_char
  obtain ⟨x,hx,e⟩ := (mem_grade K _).mp
    (G.fromPolynomial_grade ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hp))
  have he : G.initial h.smooth x hx = p :=
    (congrArg (G.adicIso h.smooth) e).trans (G.adicIso_fromPolynomial h.smooth p)
  have hd' := (G.initial_zero_iff h.smooth (G.inversion_raises hx)).mp
    ((G.inversion_d h.smooth hx).symm.trans ((congrArg G.polyD.d he).trans hd))
  obtain ⟨a,ha,hx'⟩ := h.adicSymbols.lift_cycle hx hd'
  refine ⟨a,ha,?_⟩
  exact (congrArg (G.adicIso h.smooth) ((term_eq_iff (adic G.m) hx ha).mpr hx').symm).trans he

include h in
theorem strict_transfer (q : ℕ) :
    Set.range (fun x => x + G.σ x) ∩ (↑(G.m ^ (q+1)) : Set A) =
      (fun x => x + G.σ x) '' (↑(G.m ^ q) : Set A) := by
  let := G.coordinate_char
  exact h.adicSymbols.strict q

end
end CharTwo.AffineGroup.Reductive

#print axioms CharTwo.AffineGroup.Reductive.lift_polynomial
#print axioms CharTwo.AffineGroup.Reductive.strict_transfer
