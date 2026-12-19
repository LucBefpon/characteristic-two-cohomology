import CharTwo.YonedaSymbols

/-!
# Computing the Yoneda product with regular functions

The predicate below compares a sequence and a fixed function inside
polynomial cohomology. The proof that each has a representative of
the other kind uses the symbol isomorphism. Its product, sum and
naturality laws refer to operations on actual sequences.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Bar.Yoneda Bar.Yoneda.Extension Symbol Frontier.Tate

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {G : AffineGroup K A} {J : AffineGroup K B}
  {p q : ℕ}
attribute [local instance] finite_first finite_dist


def fixedSymbol (G : AffineGroup K A) {q : ℕ} (a : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) : G.GrT :=
  term G.F q (Symbol.cls G.σ.toRingHom a) (cls_mem_F ha)

def ExtensionSymbol (G : AffineGroup K A) (s : G.Smooth) (x : Extension G.aug q)
    (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) : Prop :=
  G.extComparison (G.extensionClass q x.project).val = G.polyD.cls (G.initialCycle s a ha)

namespace Reductive
variable (h : G.Reductive)

theorem extension_iff (x : Extension G.aug q) (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.ExtensionSymbol h.smooth x a ha ↔
      (G.extensionClass q x.project).val = h.extSymbol (G.fixedSymbol a ha) := by
  have e := h.extSymbol_formula q a ha
  exact ⟨fun hx => G.extComparison.injective (Eq.trans hx e.symm),
    fun hx => (congrArg G.extComparison hx).trans e⟩

theorem extension_iff_order (x : Extension G.aug q) (a : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) :
    G.ExtensionSymbol h.smooth x a ha ↔ x.project = h.orderYoneda q
      (G.orderClass q (Symbol.cls G.σ.toRingHom a) (G.orderSpace_mem.mpr (cls_mem_F ha))) := by
  have e := h.orderYoneda_class q _ (cls_mem_F ha)
  refine (h.extension_iff x a ha).trans ⟨?_,?_⟩
  · exact fun hx => (G.extensionClass q).injective (Subtype.ext (hx.trans e.symm))
  · exact fun hx => (congrArg (fun y => (G.extensionClass q y).val) hx).trans e

theorem extension_has_symbol (x : Extension G.aug q) :
    ∃ (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q), G.ExtensionSymbol h.smooth x a ha := by
  obtain ⟨y,hy⟩ := (h.orderYoneda q).surjective x.project
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective (G.higherOrder q) y
  obtain ⟨a,ha,he⟩ := mem_F.mp (G.orderSpace_mem.mp z.property)
  refine ⟨a,ha,(h.extension_iff_order x a ha).mpr ?_⟩
  exact hy.symm.trans (congrArg (h.orderYoneda q)
    (congrArg (Submodule.Quotient.mk (p := G.higherOrder q)) (Subtype.ext he.symm)))

theorem symbol_has_extension (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    ∃ x : Extension G.aug q, G.ExtensionSymbol h.smooth x a ha := by
  obtain ⟨x,hx⟩ := Quotient.exists_rep (h.orderYoneda q (G.orderClass q
     (Symbol.cls G.σ.toRingHom a) (G.orderSpace_mem.mpr (cls_mem_F ha))))
  exact ⟨x,(h.extension_iff_order x a ha).mpr hx⟩

variable {h} {a b : fixedRing G.σ.toRingHom}

theorem same_iff_symbol {x y : Extension G.aug q} {ha : a.val ∈ G.m ^ q} {hb : b.val ∈ G.m ^ q}
    (hx : G.ExtensionSymbol h.smooth x a ha) (hy : G.ExtensionSymbol h.smooth y b hb) :
    x.Same y ↔ Symbol.cls G.σ.toRingHom a - Symbol.cls G.σ.toRingHom b ∈ G.F (q+1) := by
  rw [← G.extensionClass_same x y,(h.extension_iff x a ha).mp hx,(h.extension_iff y b hb).mp hy,
    h.extSymbol.injective.eq_iff]
  exact term_eq_iff G.F _ _

theorem product_symbol {x : Extension G.aug p} {y : Extension G.aug q}
    {ha : a.val ∈ G.m ^ p} {hb : b.val ∈ G.m ^ q}
    (hx : G.ExtensionSymbol h.smooth x a ha) (hy : G.ExtensionSymbol h.smooth y b hb) :
    G.ExtensionSymbol h.smooth (x.product y) (a*b) (mul_pow_mem ha hb) := by
  apply (h.extension_iff _ _ _).mpr
  rw [G.extensionClass_product,(h.extension_iff x a ha).mp hx,(h.extension_iff y b hb).mp hy,
    ← map_mul]
  apply congrArg h.extSymbol
  unfold fixedSymbol
  rw [term_mul]
  exact term_congr G.F (map_mul _ _ _).symm

theorem sum_symbol {x y : Self G.aug q}
    {ha : a.val ∈ G.m ^ (q+1)} {hb : b.val ∈ G.m ^ (q+1)}
    (hx : G.ExtensionSymbol h.smooth (positive x) a ha)
    (hy : G.ExtensionSymbol h.smooth (positive y) b hb) :
    G.ExtensionSymbol h.smooth (positive (x.baer y)) (a+b) ((G.m ^ (q+1)).add_mem ha hb) := by
  apply (h.extension_iff _ _ _).mpr
  rw [G.extensionClass_baer,(h.extension_iff _ a ha).mp hx,(h.extension_iff _ b hb).mp hy,
    ← map_add]
  apply congrArg h.extSymbol
  unfold fixedSymbol
  rw [term_add]
  exact term_congr G.F (map_add _ _ _).symm

theorem restrict_symbol (h : G.Reductive) {k : J.Reductive} (f : G.Hom J)
    {x : Extension J.aug q} {a : fixedRing J.σ.toRingHom} {ha : a.val ∈ J.m ^ q}
    (hx : J.ExtensionSymbol k.smooth x a ha) :
    G.ExtensionSymbol h.smooth (x.restrict f.first.dual f.first.dual_aug)
      (mapFixed f.pull.toRingHom f.inv a) (f.pull_mem_pow ha) := by
  apply (h.extension_iff _ _ _).mpr
  rw [← f.pullExt_sequence,(k.extension_iff _ a ha).mp hx,← h.extSymbol_natural k f]
  apply congrArg h.extSymbol
  exact f.pullGrT_term (cls_mem_F ha)

theorem same_iff_transfer {x y : Extension G.aug q} {ha : a.val ∈ G.m ^ q} {hb : b.val ∈ G.m ^ q}
    (hx : G.ExtensionSymbol h.smooth x a ha) (hy : G.ExtensionSymbol h.smooth y b hb) :
    x.Same y ↔ ∃ c : A, a.val - b.val + (c + G.σ c) ∈ G.m ^ (q+1) := by
  have hab : (a-b).val ∈ G.m ^ q := (G.m ^ q).sub_mem ha hb
  rw [same_iff_symbol (h := h) hx hy,← map_sub]
  have e := h.transfer_criterion q (a-b) hab
  rw [← h.extSymbol_formula q (a-b) hab,map_eq_zero_iff _ G.extComparison.injective,
    map_eq_zero_iff _ h.extSymbol.injective,term_eq_zero_iff] at e
  exact e

theorem eval_extension {x : Extension G.aug q} {ha : a.val ∈ G.m ^ q}
    (hx : G.ExtensionSymbol h.smooth x a ha) :
    (h.extEvaluation (G.extensionClass q x.project).val).val =
      G.polyD.restrict (G.initial h.smooth a.val ha) := by
  rw [h.extEvaluation_poly,show G.extComparison (G.extensionClass q x.project).val =
    G.polyD.cls (G.initialCycle h.smooth a ha) from hx,Differential.eval_cls]
  rfl

end Reductive
end
end CharTwo.AffineGroup
