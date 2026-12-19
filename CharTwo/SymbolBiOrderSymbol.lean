import CharTwo.SymbolBiOrderLinear

/-! # Untwisted symbols of Tate classes in self-Ext -/

noncomputable section
open CharTwo.Symbol Frontier.Tate
namespace CharTwo.AffineGroup
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  (G : AffineGroup K A)

/-- The inverse scalar twist of the order filtration. -/
abbrev uOrder (q : ℕ) := Untwist.sub (G.orderSpace q)

abbrev uDegree [Algebra.FiniteType K A] (q : ℕ) : Submodule K (Untwist K G.FirstExt) := Untwist.sub (G.FirstExtq q)

theorem mem_uOrder {x : Untwist K G.T} {q : ℕ} :
    x ∈ G.uOrder q ↔ x.val ∈ G.F q := G.orderSpace_mem

theorem mem_uOrderAt {x : Untwist K G.T} {q : ℤ} :
    x ∈ G.uOrder q.toNat ↔ x.val ∈ G.orderAt q := G.mem_uOrder

theorem uOrder_zero : G.uOrder 0 = ⊤ := by
  ext x
  rw [G.mem_uOrder,Filtration.zero (W := G.F)]
  exact iff_of_true Submodule.mem_top Submodule.mem_top

theorem uOrder_anti : Antitone G.uOrder :=
  fun _ _ h _ hx => G.mem_uOrder.mpr (Filtration.down (W := G.F) h (G.mem_uOrder.mp hx))

theorem uOrder_mul {x y : Untwist K G.T} {p q : ℕ}
    (hx : x ∈ G.uOrder p) (hy : y ∈ G.uOrder q) : x*y ∈ G.uOrder (p+q) :=
  G.mem_uOrder.mpr (Symbol.mul_mem (G.mem_uOrder.mp hx) (G.mem_uOrder.mp hy))

namespace Reductive
variable [Algebra.FiniteType K A] {G} (h : G.Reductive)

def initialUntwist (q : ℕ) : G.uOrder q →ₗ[K] Untwist K G.FirstExt :=
  let t := h.orderSumSymbol.toLinearMap.comp <|
    (DirectSum.lof K ℤ G.orderQuotient q).comp (G.higherOrder q).mkQ
  let r : G.uOrder q → G.orderSpace q := fun x => ⟨x.val.val,x.property⟩
  { toFun := fun x => Untwist.of K _ (t (r x))
    map_add' := fun x y => by
      change Untwist.of K _ (t (r x + r y)) = _
      rw [map_add,map_add]
    map_smul' := fun c x => by
      have hr : r (c • x) = c^2 • r x := Subtype.ext (Untwist.val_smul c x.val)
      rw [hr,map_smul,RingHom.id_apply,Untwist.smul_of] }

theorem initialUntwist_val (q : ℕ) (x : G.uOrder q) :
    (h.initialUntwist q x).val = h.orderSumSymbol (G.orderTerm q x.val.val x.property) := rfl

theorem initialUntwist_formula (q : ℕ) (a : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) :
    G.extComparison (h.initialUntwist q
      ⟨Untwist.of K _ (Symbol.cls G.σ.toRingHom a),G.mem_uOrder.mpr (cls_mem_F ha)⟩).val =
      G.polyD.cls (G.initialCycle h.smooth a ha) := h.orderSumSymbol_formula q a ha

theorem initialUntwist_zero (q : ℕ) (x : G.uOrder q) :
    h.initialUntwist q x = 0 ↔ x.val ∈ G.uOrder (q+1) := by
  change h.orderSumSymbol (G.orderTerm q x.val.val x.property) = 0 ↔
    x.val.val ∈ G.orderAt (↑(q+1) : ℤ)
  rw [map_eq_zero_iff _ h.orderSumSymbol.injective]
  erw [G.orderTerm_zero_iff, Nat.cast_add,
    Nat.cast_one]

theorem initialUntwist_degree (q : ℕ) (x : G.uOrder q) :
    h.initialUntwist q x ∈ G.uDegree q :=
  (h.orderSumSymbol_degree _ _).mpr (G.orderTerm_mem q _ _)

theorem initialUntwist_class (q : ℕ) (x : G.uOrder q) :
    h.initialUntwist q x = Untwist.of K G.FirstExt
      (h.orderExt q (G.orderClass q x.val.val x.property)).val :=
  congrArg (Untwist.of K _) (h.orderSumSymbol_of q _)

theorem initialUntwist_mul {p q : ℕ} (x : G.uOrder p) (y : G.uOrder q) :
    h.initialUntwist p x * h.initialUntwist q y =
      h.initialUntwist (p+q) ⟨x.val*y.val,G.uOrder_mul x.property y.property⟩ := by
  simp only [h.initialUntwist_class, ← map_mul (Untwist.of K G.FirstExt)]
  exact congrArg (Untwist.of K _) (h.orderExt_mul p q _ _
    (G.mem_uOrder.mp x.property) (G.mem_uOrder.mp y.property))

/-- Projection onto one cohomological label using the given symbol comparison. -/
def initialProject (q : ℕ) : Untwist K G.FirstExt →+ Untwist K G.FirstExt :=
  (Untwist.of K G.FirstExt).toAddMonoidHom.comp <| h.extSymbol.toAddMonoidHom.comp <|
    (G.orderProject q).comp <| h.extSymbol.symm.toAddMonoidHom.comp
      (Untwist.of K G.FirstExt).symm.toAddMonoidHom

theorem initialProject_apply (q i : ℕ) {y : Untwist K G.FirstExt} (hy : y ∈ G.uDegree i) :
    h.initialProject q y = if q = i then y else 0 := by
  have hm : h.extSymbol.symm y.val ∈ LinearMap.range (G.orderInto i) := by
    rw [G.orderInto_range, ← h.extSymbol_degree, AlgEquiv.apply_symm_apply]
    exact hy
  obtain ⟨x,hx⟩ := hm
  change Untwist.of K _ (h.extSymbol (G.orderProject q (h.extSymbol.symm y.val))) = _
  rw [← hx, G.orderProject_orderInto]
  simp only [Nat.cast_inj]
  split
  · rw [hx,AlgEquiv.apply_symm_apply,Untwist.of_val]
  · rw [map_zero,map_zero]

def splitSymbols : BiOrder.OrderSymbols G.uOrder G.uDegree where
  first := G.uOrder_zero
  down := G.uOrder_anti
  separated x hx := by
    have hm : x.val ∈ ⨅ q, G.F q := Ideal.mem_iInf.mpr fun q => G.mem_uOrder.mp (hx q)
    rw [((theoremAFields K).at_group G h).separated] at hm
    exact hm
  symbol := h.initialUntwist
  kernel := h.initialUntwist_zero
  graded := h.initialUntwist_degree
  proj := h.initialProject
  same i _ hy := (h.initialProject_apply i i hy).trans (ite_eq_left rfl)
  other i j hj _ hy := (h.initialProject_apply i j hy).trans (ite_eq_right hj.symm)

end Reductive
end CharTwo.AffineGroup
