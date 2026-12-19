import CharTwo.SymbolBiOrderSymbol

/-! # Rational restriction and the height bound for the untwisted order symbol -/

noncomputable section
namespace CharTwo.AffineGroup
set_option autoImplicit false

variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {G : AffineGroup K A}

namespace Representation

theorem stable_rep (hd : G.separating) {V : G.Representation M} {P : Submodule K M}
    (hs : Symbol.Weights.Stable V.onPoints P) :
    ∃ X : G.Representation P, X.Intertwines V P.subtype ∧
      TestMap X V P.subtype ∧ ∀ g x, (X.onPoints g x).val = V.onPoints g x.val := by
  obtain ⟨X,hX⟩ := induce V P.subtype P.subtype_injective (fun u x => by
    rw [Submodule.range_subtype]
    exact stable_of_points hd V _ hs x.property u)
  exact ⟨X,hX,(intertwines_test _ _ _).mp hX,fun g x =>
    ((intertwines_points hd _ _ _).mp hX g x).symm⟩

theorem subtype_level [Infinite K] {F : G.Flag} (d : F.Data)
    {V : G.Representation M} {P : Submodule K M} {X : G.Representation P}
    (hp : ∀ g x, (X.onPoints g x).val = V.onPoints g x.val) (m : ℤ) (x : P) :
    x ∈ d.W X m ↔ x.val ∈ d.W V m := by
  have hm (g : G.Point K) (y : P) : P.subtype (X.onPoints g y) = V.onPoints g (P.subtype y) :=
    hp g y
  refine ⟨(d.split X).level_map (d.split V) P.subtype hm,fun hx g i hi => ?_⟩
  apply P.subtype_injective
  rw [(d.split X).natural (d.split V) P.subtype (fun t _ => hm t),hm,map_zero]
  exact hx g i hi

theorem map_level [Infinite K] {F : G.Flag} (d : F.Data) (hd : G.separating)
    {V : G.Representation M} {Y : G.Representation N} {P : Submodule K M}
    (hs : Symbol.Weights.Stable V.onPoints P) (f : P →ₗ[K] N)
    (hf : ∀ g x, Y.onPoints g (f x) = f ⟨V.onPoints g x.val,hs g _ x.property⟩)
    (m : ℤ) (x : P) (hx : x.val ∈ d.W V m) : f x ∈ d.W Y m := by
  obtain ⟨X,_,_,hp⟩ := stable_rep hd hs
  exact (d.split X).level_map (d.split Y) f (fun g y =>
    (congrArg f (Subtype.ext (hp g y))).trans (hf g y).symm)
    ((subtype_level d hp m x).mpr hx)

end Representation

namespace Reductive
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (h : G.Reductive)

theorem uOrder_stable (q : ℕ) :
    Symbol.Weights.Stable (G.tateUntwist h.smooth).rep.onPoints (G.uOrder q) := by
  intro g x hx
  erw [AlgebraAction.act_rep,AlgebraAction.untwist_act]
  obtain ⟨hg,_⟩ := h.orderAction_induced q x.val hx (G.pointDual g)
  rw [← AlgebraAction.act_rep]
  exact hg

omit [IsAlgClosed K] in
private theorem initialUntwist_direct (q : ℕ) (x : G.uOrder q) :
    h.initialUntwist q x = Untwist.equiv h.orderSumSymbol
      (Untwist.of K G.OrderSum (G.orderTerm q x.val.val x.property)) := rfl

private theorem initialUntwist_source (q : ℕ) (g : G.Point K) (x : G.uOrder q) :
    h.orderUntwist.act g (Untwist.of K G.OrderSum (G.orderTerm q x.val.val x.property)) =
      Untwist.of K G.OrderSum
        (G.orderTerm q ((G.tateUntwist h.smooth).rep.onPoints g x.val).val
          (h.uOrder_stable q g x.val x.property)) := by
  obtain ⟨hg,he⟩ := h.orderAction_induced q x.val.val x.property (G.pointDual g)
  have ht : ((G.tateUntwist h.smooth).rep.onPoints g x.val).val =
      G.tateAction.rep.action (G.pointDual g) x.val.val := by
    erw [AlgebraAction.act_rep,AlgebraAction.untwist_act,← AlgebraAction.act_rep]
    rfl
  let c : G.orderSpace q → G.OrderSum := fun x => G.orderTerm q x.val x.property
  have hc : G.orderTerm q _ hg = G.orderTerm q
      ((G.tateUntwist h.smooth).rep.onPoints g x.val).val (h.uOrder_stable q g _ x.property) := by
    change c ⟨_,hg⟩ = c ⟨((G.tateUntwist h.smooth).rep.onPoints g x.val).val,
      h.uOrder_stable q g _ x.property⟩
    exact congrArg c (Subtype.ext ht.symm)
  erw [AlgebraAction.untwist_act,← AlgebraAction.act_rep]
  exact congrArg (Untwist.of K _) (he.trans hc)

theorem initialUntwist_points (q : ℕ) (g : G.Point K) (x : G.uOrder q) :
    (G.extUntwist h.smooth).rep.onPoints g (h.initialUntwist q x) =
      h.initialUntwist q ⟨(G.tateUntwist h.smooth).rep.onPoints g x.val,
        h.uOrder_stable q g _ x.property⟩ := by
  simp only [h.initialUntwist_direct,AlgebraAction.act_rep (G.extUntwist h.smooth),
    h.untwistOrderSymbol.act,h.initialUntwist_source]

theorem initialUntwist_rational (q : ℕ) :
    ∃ X : G.Representation (G.uOrder q),
      Representation.TestMap X (G.tateUntwist h.smooth).rep (G.uOrder q).subtype ∧
      Representation.TestMap X (G.extUntwist h.smooth).rep (h.initialUntwist q) := by
  let hd := G.separating_of_smooth h.smooth
  obtain ⟨X,_,ht,hp⟩ := Representation.stable_rep hd (h.uOrder_stable q)
  refine ⟨X,ht,(Representation.intertwines_test _ _ _).mp
    ((Representation.intertwines_points hd _ _ _).mpr fun g x => ?_)⟩
  exact (h.initialUntwist_points q g x).trans
    (congrArg (h.initialUntwist q) (Subtype.ext (hp g x).symm))

theorem initialUntwist_height {F : G.Flag} (d : F.Data) (m : ℤ) (q : ℕ)
    (x : G.uOrder q) (hx : x.val ∈ d.W (G.tateUntwist h.smooth).rep m) :
    h.initialUntwist q x ∈ d.W (G.extUntwist h.smooth).rep m :=
  Representation.map_level d (G.separating_of_smooth h.smooth) (h.uOrder_stable q)
    (h.initialUntwist q) (h.initialUntwist_points q) m x hx

end Reductive
end CharTwo.AffineGroup
