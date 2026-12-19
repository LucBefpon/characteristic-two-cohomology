import CharTwo.SymbolBiOrderHeightSum
import CharTwo.SymbolBiOrderTransfer

/-! # Rational quotient actions on the assembled height comparison -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)
open scoped DirectSum

def extHeightRep (m : ℤ) : G.Representation ((d.extChain h).stepQuotient m) :=
  ((d.extRows h).height_rep (G.separating_of_smooth h.smooth) m).choose

theorem extHeight_action (m : ℤ) :
    d.OnHeight (G.extUntwist h.smooth) m (d.extHeightRep h m) :=
  ((d.extRows h).height_rep (G.separating_of_smooth h.smooth) m).choose_spec

theorem orderInHeight_stable (m : ℤ) (q : ℕ) :
    Symbol.Weights.Stable (d.tateHeightRep h m).onPoints (d.orderInHeight h m q) :=
  (d.tateHeight_action h m).image_stable (h.uOrder_stable q)

def orderHeightClass (m : ℤ) (q : ℕ) :
    d.orderInHeight h m q →ₗ[K] d.orderHeightGrade h m q :=
  (BiOrder.Compatible.next G.uOrder (d.tateChain h) m q).mkQ

theorem orderHeightClass_surjective (m : ℤ) (q : ℕ) :
    Function.Surjective (d.orderHeightClass h m q) :=
  Submodule.Quotient.mk_surjective _

theorem orderHeightClass_zero (m : ℤ) (q : ℕ) (x : d.orderInHeight h m q) :
    d.orderHeightClass h m q x = 0 ↔ x.val ∈ d.orderInHeight h m (q+1) :=
  Submodule.Quotient.mk_eq_zero _

theorem orderHeightClass_exact (m : ℤ) (q : ℕ) :
    Function.Exact (Submodule.inclusion (d.orderInHeight_anti h m (Nat.le_succ q)))
      (d.orderHeightClass h m q) := by
  rw [LinearMap.exact_iff,Submodule.range_inclusion]
  exact Submodule.ext (fun x => d.orderHeightClass_zero h m q x)

theorem orderHeightClass_exact_test (m : ℤ) (q : ℕ) (S : Type) [CommRing S] [Algebra K S] :
    Function.Exact ((Submodule.inclusion
      (d.orderInHeight_anti h m (Nat.le_succ q))).baseChange S)
      ((d.orderHeightClass h m q).baseChange S) ∧
    Function.Surjective ((d.orderHeightClass h m q).baseChange S) :=
  ⟨Representation.exact_test S (d.orderHeightClass_exact h m q)
    (d.orderHeightClass_surjective h m q),
    LinearMap.baseChange_surjective S (d.orderHeightClass_surjective h m q)⟩

theorem jointComparison_act (m : ℤ) (q : ℕ) (g : G.Point K) (x : d.orderInHeight h m q) :
    (d.extHeightRep h m).onPoints g (d.jointComparison h m q (d.orderHeightClass h m q x)).val =
      (d.jointComparison h m q (d.orderHeightClass h m q
        ⟨_,d.orderInHeight_stable h m q g x.val x.property⟩)).val := by
  revert x
  refine ((d.tateChain h).meetClass_surjective (G.uOrder q) m).forall.mpr ?_
  intro x
  let V := G.tateUntwist h.smooth
  let y : (d.tateChain h).meetAt (G.uOrder q) m :=
    ⟨V.act g x.val,(V.act_rep g x.val) ▸ h.uOrder_stable q g _ x.property.1,
      d.W_act V x.property.2 g⟩
  have hy : (⟨_,d.orderInHeight_stable h m q g _
      ((d.tateChain h).meetClass (G.uOrder q) m x).property⟩ : d.orderInHeight h m q) =
      (d.tateChain h).meetClass (G.uOrder q) m y :=
    Subtype.ext (d.tateHeight_action h m g ⟨x.val,x.property.2⟩)
  refine Eq.trans ?_ (congrArg (fun z : d.orderInHeight h m q =>
    (d.jointComparison h m q (d.orderHeightClass h m q z)).val) hy.symm)
  have hc (z : (d.tateChain h).meetAt (G.uOrder q) m) :
      (d.jointComparison h m q (d.orderHeightClass h m q
        ((d.tateChain h).meetClass (G.uOrder q) m z))).val =
        (d.extChain h).stepClass m ⟨h.initialUntwist q ⟨z.val,z.property.1⟩,
          h.initialUntwist_height d m q _ z.property.2⟩ := d.jointComparison_formula h m q z
  refine (congrArg ((d.extHeightRep h m).onPoints g) (hc x)).trans
    (Eq.trans ?_ (hc y).symm)
  refine (d.extHeight_action h m g ⟨h.initialUntwist q ⟨x.val,x.property.1⟩,
    h.initialUntwist_height d m q _ x.property.2⟩).trans ?_
  refine congrArg ((d.extChain h).stepClass m) (Subtype.ext ?_)
  exact ((G.extUntwist h.smooth).act_rep g _).symm.trans
    ((h.initialUntwist_points q g _).trans
      (congrArg (h.initialUntwist q) (Subtype.ext (V.act_rep g x.val))))

theorem heightOrder_rational (m : ℤ) :
    ∃ Z : G.Representation (d.orderHeightSum h m),
      Representation.QuotientAction (d.orderHeightGrade h m) Z (d.tateHeightRep h m)
        (d.orderInHeight h m) (d.orderHeightClass h m) ∧
      Representation.TestMap Z (d.extHeightRep h m) (d.heightOrderEquiv h m).toLinearMap ∧
      Representation.TestMap (d.extHeightRep h m) Z (d.heightOrderEquiv h m).symm.toLinearMap := by
  apply Representation.sum_transfer (d.orderHeightGrade h m) (d.tateHeightRep h m)
    (d.extHeightRep h m) (d.orderInHeight h m) (d.orderHeightClass h m) (d.heightOrderEquiv h m)
    (G.separating_of_smooth h.smooth) (d.orderHeightClass_surjective h m) (d.orderInHeight_stable h m)
  intro q g x
  exact (congrArg ((d.extHeightRep h m).onPoints g)
    (d.heightOrderEquiv_entry h m q (d.orderHeightClass h m q x))).trans
    ((d.jointComparison_act h m q g x).trans (d.heightOrderEquiv_entry h m q
      (d.orderHeightClass h m q ⟨_,d.orderInHeight_stable h m q g x.val x.property⟩)).symm)

end CharTwo.AffineGroup.Flag.Data
