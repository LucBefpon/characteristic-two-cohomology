import CharTwo.OrderQuotient
import CharTwo.DerivedNaturality

/-!
# Symbols on literal successive quotients, with values in Ext

A degree-q class maps to zero precisely when a transfer raises the
order of a fixed representative. Thus the symbol is defined for all
admissible representatives, even if a different lift has higher order.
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


include h in
theorem orderAt_separated : (⨅ j : ℤ, G.orderAt j) = ⊥ := by
  apply bot_unique
  rw [← ((theoremAFields K).at_group G h).separated]
  exact le_iInf fun q => (iInf_le _ (q : ℤ)).trans (G.orderAt_nat q).le

theorem extSymbol_map (q : ℕ) :
    (grade K G.F q).map h.extSymbol.toLinearMap = G.FirstExtq q := by
  apply Submodule.ext
  intro x
  obtain ⟨y,rfl⟩ := h.extSymbol.surjective x
  rw [h.extSymbol_degree]
  exact ⟨fun ⟨z,hz,he⟩ => h.extSymbol.injective he ▸ hz,fun hy => ⟨y,hy,rfl⟩⟩

def orderExt (q : ℕ) : G.orderQuotient q ≃ₗ[K] G.FirstExtq q :=
  (G.orderEquiv q).trans (h.extSymbol.toLinearEquiv.ofSubmodules _ _ (h.extSymbol_map q))

theorem orderExt_class (q : ℕ) (x : G.T) (hx : x ∈ G.F q) :
    (h.orderExt q (G.orderClass q x (G.orderSpace_mem.mpr hx))).val =
      h.extSymbol (term G.F q x hx) := rfl

theorem orderExt_mul (p q : ℕ) (x y : G.T) (hx : x ∈ G.F p) (hy : y ∈ G.F q) :
    (h.orderExt p (G.orderClass p x (G.orderSpace_mem.mpr hx))).val *
        (h.orderExt q (G.orderClass q y (G.orderSpace_mem.mpr hy))).val =
      (h.orderExt (p+q) (G.orderClass (↑(p+q) : ℤ) (x*y)
        (G.orderSpace_mem.mpr (Symbol.mul_mem hx hy)))).val := by
  exact (map_mul h.extSymbol (term G.F p x hx) (term G.F q y hy)).symm.trans
    (congrArg h.extSymbol (term_mul G.F hx hy))

theorem orderExt_formula (q : ℕ) (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.extComparison (h.orderExt q (G.orderClass q (Symbol.cls G.σ.toRingHom a)
        (G.orderSpace_mem.mpr (cls_mem_F ha)))).val =
      G.polyD.cls (G.initialCycle h.smooth a ha) :=
  h.extSymbol_formula q a ha

theorem transfer_criterion (q : ℕ) (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.polyD.cls (G.initialCycle h.smooth a ha) = 0 ↔
      ∃ b : A, a.val + (b + G.σ b) ∈ G.m ^ (q+1) := by
  rw [← h.extSymbol_formula, map_eq_zero_iff _ G.extComparison.injective,
    map_eq_zero_iff _ h.extSymbol.injective,term_eq_zero_iff,mem_F]
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨b,hb⟩ := (Symbol.cls_eq_iff z a).mp he
    refine ⟨b,?_⟩
    change b + G.σ b = z.val - a.val at hb
    rwa [hb,add_sub_cancel]
  rintro ⟨b,hb⟩
  let z : fixedRing G.σ.toRingHom := ⟨a.val + (b + G.σ b),by
    change G.σ (a.val + (b + G.σ b)) = _
    rw [map_add,map_add,G.involutive b,show G.σ a.val = a.val from a.property,
      add_comm (G.σ b),RingHom.id_apply]⟩
  refine ⟨z,hb,(Symbol.cls_eq_iff z a).mpr ⟨b,?_⟩⟩
  exact (add_sub_cancel_left a.val (b + G.σ b)).symm

end AffineGroup.Reductive
end
end CharTwo
