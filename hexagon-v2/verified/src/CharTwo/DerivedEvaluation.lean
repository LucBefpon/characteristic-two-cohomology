import CharTwo.DerivedAction
import CharTwo.Fields

/-!
# The three algebra equivalences in the derived model

The maps use the injective-resolution model of self-Ext. The first
two maps have the exact codomains in the manuscript. The symbol map
is characterized by its value in every order on all admissible
representatives, as a polynomial cohomology class.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open AffineGroup Symbol Frontier.Tate

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {J : AffineGroup K B}


namespace AffineGroup.Reductive
variable [CharP K 2] [Algebra.FiniteType K A] (h : G.Reductive)


def extEvaluation : G.FirstExt ≃ₐ[K] (G.coneAction h.smooth).firstInvariants :=
  G.barExt.symm.trans
    (AlgEquiv.ofBijective (G.evalHFirst h.smooth) ((theoremAFields K).at_group G h).cohomology.bijective)

def tateEvaluation : G.T ≃ₐ[K] (G.involutionAction h.smooth).firstInvariants :=
  AlgEquiv.ofBijective (G.evalTFirst h.smooth) ((theoremAFields K).at_group G h).tate.bijective

def symbols : G.SymbolIso h.smooth := ((theoremAFields K).at_group G h).symbols.choose

def extSymbol : G.GrT ≃ₐ[K] G.FirstExt := h.symbols.equiv.trans G.barExt

theorem extEvaluation_bar (x : G.H) :
    h.extEvaluation (G.barExt x) = G.evalHFirst h.smooth x := by
  change G.evalHFirst h.smooth (G.barExt.symm (G.barExt x)) = _
  rw [AlgEquiv.symm_apply_apply]

theorem extEvaluation_poly (x : G.FirstExt) :
    (h.extEvaluation x).val = G.polyD.eval (G.extComparison x) := rfl

theorem extEvaluation_cycle (z : G.polyD.cycles) :
    (h.extEvaluation (G.extComparison.symm (G.polyD.cls z))).val = G.polyD.restrict z.val := by
  rw [extEvaluation_poly,AlgEquiv.apply_symm_apply,Differential.eval_cls]

theorem tateEvaluation_fixed (a : fixedRing G.σ.toRingHom) :
    (h.tateEvaluation (Symbol.cls G.σ.toRingHom a)).val = Inversion.restrict G.σ a.val := rfl

theorem extEvaluation_degree (q : ℕ) (x : G.FirstExt) :
    (h.extEvaluation x).val ∈ G.coneDegree q ↔ x ∈ G.FirstExtq q := by
  obtain ⟨b,rfl⟩ := G.barExt.surjective x
  rw [extEvaluation_bar,G.barExt_mem_iff]
  exact ((theoremAFields K).at_group G h).degree b q

theorem extSymbol_apply (x : G.GrT) : h.extSymbol x = G.barExt (h.symbols.equiv x) := rfl

theorem extSymbol_degree (q : ℕ) (x : G.GrT) :
    h.extSymbol x ∈ G.FirstExtq q ↔ x ∈ grade K G.F q := by
  rw [extSymbol_apply,barExt_mem_iff,h.symbols.graded]

theorem extSymbol_formula (q : ℕ) (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.extComparison (h.extSymbol (term G.F q (Symbol.cls G.σ.toRingHom a) (cls_mem_F ha))) =
      G.polyD.cls (G.initialCycle h.smooth a ha) := by
  rw [extSymbol_apply,h.symbols.formula,extComparison,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,
    G.initialClass_poly]

theorem extSymbol_unique (e : G.GrT ≃ₐ[K] G.FirstExt)
    (he : ∀ q (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q),
      G.extComparison (e (term G.F q (Symbol.cls G.σ.toRingHom a) (cls_mem_F ha))) =
        G.polyD.cls (G.initialCycle h.smooth a ha)) :
    e = h.extSymbol := by
  apply AlgEquiv.ext
  intro x
  induction x using gr_induction G.F with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,hx,hy,map_add]
  | hom q b hb =>
    obtain ⟨a,ha,rfl⟩ := mem_F.mp hb
    apply G.extComparison.injective
    rw [he q a ha,h.extSymbol_formula]

include h in
theorem ext_ring : RingConclusion K G.FirstExt :=
  ((theoremAFields K).at_group G h).cohomology_ring.transfer G.barExt

end AffineGroup.Reductive
end
end CharTwo
