import CharTwo.BarGraded
import CharTwo.Interpretations

/-!
# The three maps in the introduction, with literal order quotients

The self-extension ring is formed from derived composition. The source
of the last map is the direct sum of F^j/F^(j+1) over the integers.
Only the formulas on representatives enter the specification of the
maps. Existence and uniqueness hold over every field of characteristic
two for a connected reductive group.
-/
namespace CharTwo.Direct
noncomputable section
open AffineGroup Symbol Frontier.Tate
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {G : AffineGroup K A} {J : AffineGroup K B}

/-- The formulas use polynomial cocycles, fixed functions and initial
polynomials, in that order. They make sense before assuming reductivity. -/
structure Maps (G : AffineGroup K A) (s : G.Smooth) where
  cup : G.FirstExt ≃ₐ[K] (G.coneAction s).firstInvariants
  tate : G.T ≃ₐ[K] (G.involutionAction s).firstInvariants
  symbol : G.OrderSum ≃ₐ[K] G.FirstExt
  cycle : ∀ z : G.polyD.cycles,
    (cup (G.extComparison.symm (G.polyD.cls z))).val = G.polyD.restrict z.val
  fixed : ∀ a : fixedRing G.σ.toRingHom,
    (tate (Symbol.cls G.σ.toRingHom a)).val = Inversion.restrict G.σ a.val
  initial : ∀ q (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q),
    G.extComparison (symbol (G.orderRepresentative a ha)) = G.polyD.cls (G.initialCycle s a ha)

def maps (h : G.Reductive) : Maps G h.smooth :=
  ⟨h.extEvaluation,h.tateEvaluation,h.orderSumSymbol,h.extEvaluation_cycle,
    h.tateEvaluation_fixed,h.orderSumSymbol_formula⟩

theorem unique (h : G.Reductive) (e : Maps G h.smooth) : e = maps h := by
  have c : e.cup = h.extEvaluation := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨z,rfl⟩ := G.extComparison.symm.surjective x
    obtain ⟨w,rfl⟩ := G.polyD.cls_surjective z
    exact Subtype.ext ((e.cycle w).trans (h.extEvaluation_cycle w).symm)
  have t : e.tate = h.tateEvaluation := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨z,rfl⟩ := cls_surjective _ x
    exact Subtype.ext ((e.fixed z).trans (h.tateEvaluation_fixed z).symm)
  have b := h.orderSumSymbol_unique e.symbol e.initial
  cases e
  dsimp only at c t b
  subst_vars
  rfl

structure Natural {s : G.Smooth} {t : J.Smooth} (f : G.Hom J)
    (e : Maps G s) (d : Maps J t) : Prop where
  cup : ∀ x, e.cup (f.pullExt x) = f.pullNFirst s t (d.cup x)
  tate : ∀ x, e.tate (f.pullT x) = f.pullIFirst s t (d.tate x)
  symbol : ∀ x, e.symbol (f.pullOrderSum x) = f.pullExt (d.symbol x)

theorem natural (h : G.Reductive) (k : J.Reductive) (f : G.Hom J)
    (e : Maps G h.smooth) (d : Maps J k.smooth) : Natural f e d := by
  rw [unique h e,unique k d]
  exact ⟨h.extEvaluation_natural k f,h.tateEvaluation_natural k f,h.orderSumSymbol_natural k f⟩

end
end CharTwo.Direct

