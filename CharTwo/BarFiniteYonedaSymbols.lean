import CharTwo.BarFiniteYonedaAction
import CharTwo.SequenceSymbols

/-!
# Symbols for finite rational extension sequences

Both kinds of representatives exist. Equality after adding a transfer
to raise the order is equivalent to having two comparison maps to a
single finite rational extension. Multiplication, addition and pullback
can all be performed on actual finite-dimensional representatives.
-/

namespace CharTwo.AffineGroup
open Bar.Yoneda.Rational Bar.Yoneda.Rational.Extension
noncomputable section
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    (G : AffineGroup K A) {p q : ℕ}
attribute [local instance] finite_first finite_dist


open Symbol Frontier.Tate

theorem sequenceClass_ext (x : G.FiniteSequence q) :
    G.smallYonedaDerived (G.sequenceClass x) = (G.extensionClass q x.toAll.project).val :=
  (G.smallYonedaDerived_sequence x).trans (congrArg Subtype.val (G.finiteYoneda_extensionClass x.project))

def FiniteExtensionSymbol (s : G.Smooth) (x : G.FiniteSequence q) (a : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) : Prop :=
  G.extComparison (G.smallYonedaDerived (G.sequenceClass x)) = G.polyD.cls (G.initialCycle s a ha)

theorem finiteExtensionSymbol_iff (s : G.Smooth) (x : G.FiniteSequence q)
    (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.FiniteExtensionSymbol s x a ha ↔ G.ExtensionSymbol s x.toAll a ha := by
  have e := congrArg G.extComparison (G.sequenceClass_ext x)
  exact ⟨fun h => e.symm.trans h,fun h => e.trans h⟩

namespace Reductive
variable {G} (h : G.Reductive)

def orderFiniteYoneda (q : ℕ) : G.orderQuotient q ≃ G.FiniteYonedaDegree q :=
  (h.orderYoneda q).trans (G.finiteYonedaClasses q).symm

theorem finiteExtension_iff_order (x : G.FiniteSequence q)
    (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.FiniteExtensionSymbol h.smooth x a ha ↔ x.project = h.orderFiniteYoneda q
      (G.orderClass q (Symbol.cls G.σ.toRingHom a) (G.orderSpace_mem.mpr (cls_mem_F ha))) := by
  rw [G.finiteExtensionSymbol_iff,h.extension_iff_order,orderFiniteYoneda,Equiv.trans_apply,
    Equiv.eq_symm_apply]
  rfl

theorem finiteExtension_has_symbol (x : G.FiniteSequence q) :
    ∃ (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q), G.FiniteExtensionSymbol h.smooth x a ha := by
  obtain ⟨a,ha,hx⟩ := h.extension_has_symbol x.toAll
  exact ⟨a,ha,(G.finiteExtensionSymbol_iff _ x a ha).mpr hx⟩

theorem symbol_has_finiteExtension (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    ∃ x : G.FiniteSequence q, G.FiniteExtensionSymbol h.smooth x a ha := by
  obtain ⟨x,hx⟩ := Quotient.exists_rep (h.orderFiniteYoneda q (G.orderClass q
     (Symbol.cls G.σ.toRingHom a) (G.orderSpace_mem.mpr (cls_mem_F ha))))
  exact ⟨x,(h.finiteExtension_iff_order x a ha).mpr hx⟩

variable {h} {a b : fixedRing G.σ.toRingHom}

theorem finiteExtension_transfer {x y : G.FiniteSequence q}
    {ha : a.val ∈ G.m ^ q} {hb : b.val ∈ G.m ^ q}
    (hx : G.FiniteExtensionSymbol h.smooth x a ha) (hy : G.FiniteExtensionSymbol h.smooth y b hb) :
    (∃ r : G.FiniteSequence q, x.Step r ∧ y.Step r) ↔
      ∃ c : A, a.val - b.val + (c + G.σ c) ∈ G.m ^ (q+1) := by
  rw [← G.finiteYoneda_common,G.finiteYoneda_classification]
  exact same_iff_transfer (h := h) ((G.finiteExtensionSymbol_iff _ _ _ _).mp hx)
    ((G.finiteExtensionSymbol_iff _ _ _ _).mp hy)

theorem finiteExtension_product {x : G.FiniteSequence p} {y : G.FiniteSequence q}
    {ha : a.val ∈ G.m ^ p} {hb : b.val ∈ G.m ^ q}
    (hx : G.FiniteExtensionSymbol h.smooth x a ha) (hy : G.FiniteExtensionSymbol h.smooth y b hb) :
    G.FiniteExtensionSymbol h.smooth (x.product y) (a*b) (mul_pow_mem ha hb) := by
  rw [G.finiteExtensionSymbol_iff,toAll_product]
  exact product_symbol (h := h) ((G.finiteExtensionSymbol_iff _ _ _ _).mp hx)
    ((G.finiteExtensionSymbol_iff _ _ _ _).mp hy)

theorem finiteExtension_iff (x : G.FiniteSequence q) (a : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) : G.FiniteExtensionSymbol h.smooth x a ha ↔
      G.smallYonedaDerived (G.sequenceClass x) = h.extSymbol (G.fixedSymbol a ha) := by
  rw [G.finiteExtensionSymbol_iff,h.extension_iff,G.sequenceClass_ext]

theorem finiteExtension_sum {x y : G.FiniteSequence q}
    {ha : a.val ∈ G.m ^ q} {hb : b.val ∈ G.m ^ q}
    (hx : G.FiniteExtensionSymbol h.smooth x a ha) (hy : G.FiniteExtensionSymbol h.smooth y b hb) :
    G.FiniteExtensionSymbol h.smooth (x.sum y) (a+b) ((G.m ^ q).add_mem ha hb) := by
  apply (finiteExtension_iff (h := h) _ _ _).mpr
  rw [G.sequenceClass_sum,map_add,(finiteExtension_iff (h := h) _ _ _).mp hx,
    (finiteExtension_iff (h := h) _ _ _).mp hy,← map_add]
  apply congrArg h.extSymbol
  unfold fixedSymbol
  rw [term_add]
  exact term_congr G.F (map_add _ _ _).symm

theorem finiteExtension_baer {x y : Self G.firstGroup p}
    {ha : a.val ∈ G.m ^ (p+1)} {hb : b.val ∈ G.m ^ (p+1)}
    (hx : G.FiniteExtensionSymbol h.smooth (positive x) a ha)
    (hy : G.FiniteExtensionSymbol h.smooth (positive y) b hb) :
    G.FiniteExtensionSymbol h.smooth (positive (x.baer y)) (a+b) ((G.m ^ (p+1)).add_mem ha hb) :=
  by
    have e := finiteExtension_sum (h := h) (x := positive x) (y := positive y) hx hy
    rw [Extension.sum] at e
    exact e

theorem finiteExtension_pull (h : G.Reductive) {H : AffineGroup K B} {k : H.Reductive}
    (f : G.Hom H) {x : H.FiniteSequence q} {a : fixedRing H.σ.toRingHom} {ha : a.val ∈ H.m ^ q}
    (hx : H.FiniteExtensionSymbol k.smooth x a ha) :
    G.FiniteExtensionSymbol h.smooth (x.restrict f.first)
      (mapFixed f.pull.toRingHom f.inv a) (f.pull_mem_pow ha) := by
  apply (G.finiteExtensionSymbol_iff h.smooth _ _ _).mpr
  rw [toAll_restrict]
  exact h.restrict_symbol (k := k) f ((H.finiteExtensionSymbol_iff _ _ _ _).mp hx)

end Reductive

end
end CharTwo.AffineGroup
