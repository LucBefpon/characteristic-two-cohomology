import CharTwo.FamilyFlat
import CharTwo.FamilySquare

/-!
# The special fibers and the specified symbol at zero

The two quotients by the parameter are polynomial cochains and
self-Ext. The projection on cochains intertwines the actual operators.
For every relative cycle, projection followed by taking its class
agrees with first taking its Tate coefficients and then the symbol.
-/
namespace CharTwo.AffineGroup
noncomputable section
open Family Symbol Frontier.Tate
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]

variable {G : AffineGroup K A} [Algebra.FiniteType K A]

namespace Reductive
variable (h : G.Reductive)

def specialAdic : G.adicRees →ₐ[K] G.Q :=
  (G.adicIso h.smooth).toAlgHom.comp (special K (adic G.m))

def specialTate : G.tateRees →ₐ[K] G.FirstExt :=
  h.extSymbol.toAlgHom.comp (special K G.F)

theorem specialAdic_onto : Function.Surjective h.specialAdic :=
  (G.adicIso h.smooth).surjective.comp (special_surjective K (adic G.m))

theorem specialTate_onto : Function.Surjective h.specialTate :=
  h.extSymbol.surjective.comp (special_surjective K G.F)

theorem specialAdic_zero (x : G.adicRees) : h.specialAdic x = 0 ↔ t K (adic G.m) ∣ x :=
  (map_eq_zero_iff (G.adicIso h.smooth) (G.adicIso h.smooth).injective).trans
    (special_zero K (adic G.m) x)

theorem specialTate_zero (x : G.tateRees) : h.specialTate x = 0 ↔ t K G.F ∣ x :=
  (map_eq_zero_iff h.extSymbol h.extSymbol.injective).trans (special_zero K G.F x)

theorem specialAdic_formula {q : ℕ} {x : A} (hx : x ∈ G.m ^ q) :
    h.specialAdic (liftTerm K (adic G.m) q x hx) = G.initial h.smooth x hx :=
  congrArg (G.adicIso h.smooth) (special_lift K (adic G.m) hx)

theorem specialTate_formula {q : ℕ} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.extComparison (h.specialTate (liftTerm K G.F q (Symbol.cls G.σ.toRingHom a) (cls_mem_F ha))) =
      G.polyD.cls (G.initialCycle h.smooth a ha) := by
  exact (congrArg (fun x => G.extComparison (h.extSymbol x))
    (special_lift K G.F (cls_mem_F ha))).trans (h.extSymbol_formula q a ha)

theorem specialAdic_chain (x : G.adicRees) :
    G.polyD.d (h.specialAdic x) = h.specialAdic (G.relativeComplex.d x) := by
  let := G.coordinate_char
  exact (G.adicIso_chain h.smooth (special K (adic G.m) x)).trans
    (congrArg (G.adicIso h.smooth) (G.inversionTangent.special_operator K x))

def reducePolynomial (z : G.relativeComplex.cycles) : G.polyD.cycles :=
  ⟨h.specialAdic z.val, (h.specialAdic_chain z.val).trans
    ((congrArg h.specialAdic (G.relativeComplex.d_cycle z)).trans (map_zero _))⟩

theorem relative_square (z : G.relativeComplex.cycles) :
    G.extComparison (h.specialTate (h.relativeComparison (G.relativeComplex.cls z))) =
      G.polyD.cls (h.reducePolynomial z) := by
  let := G.coordinate_char
  let x := special K G.F (h.relativeComparison (G.relativeComplex.cls z))
  let c : G.adicD.cycles := G.inversionTangent.reduceCycle K z
  have eq : (G.adicCupIso h.smooth).symm (h.symbols.equiv x) = G.adicD.cls c :=
    h.adicSymbols.relative_square z
  have hf : h.symbols.equiv x = G.adicCupIso h.smooth (G.adicD.cls c) :=
    ((G.adicCupIso h.smooth).apply_symm_apply _).symm.trans (congrArg (G.adicCupIso h.smooth) eq)
  change G.extComparison (h.extSymbol x) = _
  rw [extSymbol_apply,extComparison,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,hf]
  change G.comparison (G.comparison.symm (G.adicCohomologyIso h.smooth (G.adicD.cls c))) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem special_lift {p : G.Q} (hp : G.polyD.d p = 0) :
    ∃ x : G.adicRees, G.relativeComplex.d x = 0 ∧ h.specialAdic x = p := by
  let := G.coordinate_char
  have hm : G.adicD.d (G.fromPolynomial p) = 0 := by
    rw [fromPolynomial_chain,hp,map_zero]
  obtain ⟨x,hx,hp'⟩ := h.adicSymbols.lift_full_cycle (G.fromPolynomial p) hm
  exact ⟨x,hx,(congrArg (G.adicIso h.smooth) hp').trans (G.adicIso_fromPolynomial h.smooth p)⟩

end Reductive
end
end CharTwo.AffineGroup
