import CharTwo.SymbolBiOrderJointRational

/-! # The literal order quotient at a maximal height bound -/

noncomputable section
namespace CharTwo.BiOrder.Compatible
set_option autoImplicit false
variable {K B E : Type} [Field K] [CommRing B] [Algebra K B] [CommRing E] [Algebra K E]
  {P : ℕ → Submodule K B} {D : ℕ → Submodule K E}
  {J : Increasing K B} {I : Increasing K E} {s : OrderSymbols P D}
  (c : Compatible J I s) (m : ℤ) (q : ℕ)

abbrev nextLevel (P : ℕ → Submodule K B) (J : Increasing K B) (m : ℤ) (q : ℕ) :=
  (J.meetAt (P (q+1)) m).comap (J.meetAt (P q) m).subtype

theorem initial_ker : LinearMap.ker (c.initial m q) = nextLevel P J m q := by
  ext x
  rw [LinearMap.mem_ker,c.initial_zero]
  exact ⟨fun h => ⟨h,x.property.2⟩,fun h => h.1⟩

def initialEquiv : (J.meetAt (P q) m ⧸ nextLevel P J m q) ≃ₗ[K] I.meetAt (D q) m :=
  (Submodule.quotEquivOfEq _ _ (c.initial_ker m q).symm).trans
    ((c.initial m q).quotKerEquivOfSurjective (c.initial_surjective m q))

theorem initialEquiv_mk (x : J.meetAt (P q) m) :
    c.initialEquiv m q (Submodule.Quotient.mk x) = c.initial m q x := by
  rw [initialEquiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem initial_exact :
    Function.Exact (Submodule.inclusion (show J.meetAt (P (q+1)) m ≤ J.meetAt (P q) m from
      inf_le_inf_right _ (s.down (Nat.le_succ q)))) (c.initial m q) := by
  rw [LinearMap.exact_iff,Submodule.range_inclusion,c.initial_ker]

abbrev levelQuot (P : ℕ → Submodule K B) (J : Increasing K B) (m : ℤ) (q : ℕ) :=
  J.meetAt (P q) m ⧸ nextLevel P J m q

def levelClass (P : ℕ → Submodule K B) (J : Increasing K B) (m : ℤ) (q : ℕ) :
    J.meetAt (P q) m →ₗ[K] levelQuot P J m q :=
  (nextLevel P J m q).mkQ

theorem levelClass_surjective (P : ℕ → Submodule K B) (J : Increasing K B) (m : ℤ) (q : ℕ) :
    Function.Surjective (levelClass P J m q) := Submodule.Quotient.mk_surjective _

end CharTwo.BiOrder.Compatible

namespace CharTwo.AffineGroup.Flag.Data
open BiOrder
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)

abbrev levelOrderGrade (m : ℤ) (q : ℕ) :=
  Compatible.levelQuot G.uOrder (d.tateChain h) m q

def levelOrderEquiv (m : ℤ) (q : ℕ) :
    d.levelOrderGrade h m q ≃ₗ[K] (G.uDegree q ⊓ d.extLevel h m : Submodule K _) :=
  (d.order_compatible h).initialEquiv m q

theorem levelOrderEquiv_formula (m : ℤ) (q : ℕ) (x : (d.tateChain h).meetAt (G.uOrder q) m) :
    (d.levelOrderEquiv h m q (Compatible.levelClass G.uOrder (d.tateChain h) m q x)).val = h.initialUntwist q ⟨x.val,x.property.1⟩ :=
  congrArg Subtype.val ((d.order_compatible h).initialEquiv_mk m q x)

theorem levelOrder_stable (m : ℤ) (q : ℕ) :
    Symbol.Weights.Stable (G.tateUntwist h.smooth).rep.onPoints
      ((d.tateChain h).meetAt (G.uOrder q) m) :=
  fun g x hx => ⟨h.uOrder_stable q g x hx.1,
    (d.split (G.tateUntwist h.smooth).rep).level_stable m g x hx.2⟩

theorem levelOrder_rational (m : ℤ) (q : ℕ) :
    ∃ (U : G.Representation ((d.tateChain h).meetAt (G.uOrder q) m))
      (V : G.Representation (d.levelOrderGrade h m q))
      (W : G.Representation ↥((d.extChain h).meetAt (G.uDegree q) m)),
      Representation.TestMap U (G.tateUntwist h.smooth).rep
        ((d.tateChain h).meetAt (G.uOrder q) m).subtype ∧
      Representation.TestMap U V (Compatible.levelClass G.uOrder (d.tateChain h) m q) ∧
      Representation.TestMap W (G.extUntwist h.smooth).rep
        ((d.extChain h).meetAt (G.uDegree q) m).subtype ∧
      Representation.TestMap V W (d.levelOrderEquiv h m q).toLinearMap ∧
      Representation.TestMap W V (d.levelOrderEquiv h m q).symm.toLinearMap := by
  let p := (Compatible.levelClass G.uOrder (d.tateChain h) m q)
  have he (g : G.Point K) (x : (d.tateChain h).meetAt (G.uOrder q) m) :
      (G.extUntwist h.smooth).rep.onPoints g (d.levelOrderEquiv h m q (p x)).val =
        (d.levelOrderEquiv h m q (p ⟨_,d.levelOrder_stable h m q g x.val x.property⟩)).val :=
    (congrArg ((G.extUntwist h.smooth).rep.onPoints g) (d.levelOrderEquiv_formula h m q x)).trans
      ((h.initialUntwist_points q g ⟨x.val,x.property.1⟩).trans
        (d.levelOrderEquiv_formula h m q ⟨_,d.levelOrder_stable h m q g x.val x.property⟩).symm)
  obtain ⟨U,V,W,hu,hv,hw,hf,hg,_⟩ := Representation.identified_quotient
    (G.separating_of_smooth h.smooth) (G.tateUntwist h.smooth).rep (G.extUntwist h.smooth).rep
    ((d.tateChain h).meetAt (G.uOrder q) m) ((d.extChain h).meetAt (G.uDegree q) m)
    p (d.levelOrderEquiv h m q) (Compatible.levelClass_surjective _ _ m q) (d.levelOrder_stable h m q) he
  exact ⟨U,V,W,hu,hv,hw,hf,hg⟩

end CharTwo.AffineGroup.Flag.Data
