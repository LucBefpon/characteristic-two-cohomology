import RatLiftProduct

/-!
# Multiplication is determined by fixed vectors and connecting maps

For any normalized universal extension, the paired connecting-map
calculation at k has exactly one output. The canonical comparison to
Theorem A is multiplicative for this independently specified operation.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {i j p q : ℕ}

namespace Delta.AtZero
variable [Module.Finite K A] {D : Delta G} (d : D.AtZero) (h : D.Universal)
  (x : D.V q (unitRep G)) (w : D.V p (unitRep G))

include h in
theorem connectingUnique : ∃! y, d.ByConnecting p w q (unitRep G) x y := by
  obtain ⟨y, hy⟩ := d.total h p w q _ x
  refine ⟨y, hy, ?_⟩
  intro z hz
  apply (d.equivAt (invZero G) h (derived_universal G) (p+q) (unitRep G)).injective
  exact (connecting_cup (d.preserve (invZero G) h (derived_universal G) hz)).trans
    (connecting_cup (d.preserve (invZero G) h (derived_universal G) hy)).symm

def renumber (D : Delta G) (e : i = j) (z : D.V i (unitRep G)) : D.V j (unitRep G) := e ▸ z

/-- A multiplication specified without a product or resolution in D.
The first variable is the class obtained from the fixed vector. -/
def product : D.V (q+p) (unitRep G) :=
  renumber D (Nat.add_comm p q) (d.total h p w q _ x).choose

theorem product_eq (y : D.V (p+q) (unitRep G)) (b : d.ByConnecting p w q (unitRep G) x y) :
    d.product h x w = renumber D (Nat.add_comm p q) y :=
  congrArg (renumber D (Nat.add_comm p q))
    ((d.connectingUnique h x w).unique (d.total h p w q _ x).choose_spec b)

end Delta.AtZero

namespace First
variable [Algebra.FiniteType K A] (G : AffineGroup K A)
attribute [local instance] finite_first finite_dist

theorem comparison_reindex (e : i = j) (z : H G.firstGroup i) :
    (comparison G j (reindex G.firstGroup e z)).val = (comparison G i z).val := by
  subst j
  rfl

/-- A direct test in the printed Ext ring with no external model as input. -/
theorem comparison_connecting (x : H G.firstGroup q) (w : H G.firstGroup p)
    (y : H G.firstGroup (p+q)) :
    (Delta.invZero G.firstGroup).ByConnecting p w q (unitRep G.firstGroup) x y ↔
      (comparison G (p+q) y).val = (comparison G q x).val * (comparison G p w).val := by
  have aux (a : H G.firstGroup (p+q))
      (b : (Delta.invZero G.firstGroup).ByConnecting p w q (unitRep G.firstGroup) x a) :
      (comparison G (p+q) a).val = (comparison G q x).val * (comparison G p w).val :=
    (congrArg (fun z => (comparison G (p+q) z).val) (connecting_cup b)).trans
      ((comparison_reindex G (Nat.add_comm q p) (cup G.firstGroup x w)).trans
        (comparison_cup G x w))
  refine ⟨aux y, fun e => ?_⟩
  obtain ⟨z, hz⟩ := (Delta.invZero G.firstGroup).total
    (derived_universal G.firstGroup) p w q _ x
  have hy := (comparison G (p+q)).injective (Subtype.ext (e.trans (aux z hz).symm))
  exact hy.symm ▸ hz

variable (D : Delta G.firstGroup) (d : D.AtZero) (h : D.Universal)
  (x : D.V q (unitRep G.firstGroup)) (w : D.V p (unitRep G.firstGroup))

theorem external_connecting (y : D.V (p+q) (unitRep G.firstGroup)) :
    d.ByConnecting p w q (unitRep G.firstGroup) x y ↔
      (external G D d h (p+q) y).val =
        (external G D d h q x).val * (external G D d h p w).val := by
  have aux (a : D.V (p+q) (unitRep G.firstGroup))
      (b : d.ByConnecting p w q (unitRep G.firstGroup) x a) :
      (external G D d h (p+q) a).val =
        (external G D d h q x).val * (external G D d h p w).val :=
    (comparison_connecting G _ _ _).mp
      (d.preserve (Delta.invZero G.firstGroup) h (derived_universal G.firstGroup) b)
  refine ⟨aux y, fun e => ?_⟩
  obtain ⟨z, hz⟩ := d.total h p w q _ x
  have hy := (external G D d h (p+q)).injective (Subtype.ext (e.trans (aux z hz).symm))
  exact hy.symm ▸ hz

theorem external_renumber (e : i = j) (z : D.V i (unitRep G.firstGroup)) :
    (external G D d h j (Delta.AtZero.renumber D e z)).val =
      (external G D d h i z).val := by
  subst j
  rfl

theorem external_product :
    (external G D d h (q+p) (d.product h x w)).val =
      (external G D d h q x).val * (external G D d h p w).val :=
  (external_renumber G D d h (Nat.add_comm p q) (d.total h p w q _ x).choose).trans
    ((external_connecting G D d h x w _).mp (d.total h p w q _ x).choose_spec)

end First
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.Delta.AtZero.connectingUnique
#print axioms CharTwo.RatCoh.First.comparison_connecting
#print axioms CharTwo.RatCoh.First.external_connecting
#print axioms CharTwo.RatCoh.First.external_product
