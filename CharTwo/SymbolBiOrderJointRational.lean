import CharTwo.SymbolBiOrderHeightRational

/-! # Every joint quotient acts by the prescribed costandard representation -/

noncomputable section
namespace CharTwo.AffineGroup.Representation
set_option autoImplicit false
variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {G : AffineGroup K A}

theorem identified_subspace (hd : G.separating) (V : G.Representation M) (W : G.Representation N)
    (S : Submodule K N) (e : M ≃ₗ[K] S)
    (he : ∀ g x, W.onPoints g (e x).val = (e (V.onPoints g x)).val) :
    ∃ T : G.Representation S, TestMap T W S.subtype ∧
      TestMap V T e.toLinearMap ∧ TestMap T V e.symm.toLinearMap := by
  have hs : Symbol.Weights.Stable W.onPoints S := by
    intro g y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    have hv := congrArg Subtype.val hx
    change (e x).val = y at hv
    rw [← hv,he]
    exact (e _).property
  obtain ⟨T,_,ht,hv⟩ := stable_rep hd hs
  have h : TestMap V T e.toLinearMap := (intertwines_test _ _ _).mp
    ((intertwines_points hd _ _ _).mpr fun g x => Subtype.ext ((hv g _).trans (he g x)))
  exact ⟨T,ht,h,transport_inverse hd V T e h⟩

theorem identified_quotient {Q : Type} [AddCommGroup Q] [Module K Q] (hd : G.separating)
    (X : G.Representation M) (W : G.Representation N) (P : Submodule K M) (S : Submodule K N)
    (p : P →ₗ[K] Q) (e : Q ≃ₗ[K] S) (hp : Function.Surjective p)
    (hs : Symbol.Weights.Stable X.onPoints P)
    (he : ∀ (g : G.Point K) (x : P), W.onPoints g (e (p x)).val =
      (e (p ⟨X.onPoints g x.val,hs g _ x.property⟩)).val) :
    ∃ (U : G.Representation P) (V : G.Representation Q) (T : G.Representation S),
      TestMap U X P.subtype ∧ TestMap U V p ∧ TestMap T W S.subtype ∧
      TestMap V T e.toLinearMap ∧ TestMap T V e.symm.toLinearMap ∧
      ∀ g x, W.onPoints g (e x).val = (e (V.onPoints g x)).val := by
  obtain ⟨U,_,hu,hU⟩ := stable_rep hd hs
  let f := S.subtype.comp e.toLinearMap
  have hf : Function.Injective f := S.subtype_injective.comp e.injective
  have hr : Symbol.Weights.Stable W.onPoints (LinearMap.range f) := by
    rintro g _ ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := hp x
    exact ⟨_,(he g x).symm⟩
  obtain ⟨V,hV⟩ := induce W f hf
    (fun u x => stable_of_points hd W _ hr (LinearMap.mem_range_self _ x) u)
  have hv := (intertwines_points hd _ _ _).mp hV
  obtain ⟨T,ht,he',hj⟩ := identified_subspace hd V W S e hv
  refine ⟨U,V,T,hu,(intertwines_test _ _ _).mp ((intertwines_points hd _ _ _).mpr ?_),ht,he',hj,hv⟩
  intro g x
  apply hf
  exact (hv g (p x)).symm.trans ((he g x).trans (congrArg
    (fun z => f (p z)) (Subtype.ext (hU g x).symm)))

end CharTwo.AffineGroup.Representation

namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)

def jointRead (m : ℤ) (q : ℕ) (i : d.Λ) : d.orderHeightGrade h m q →ₗ[K] d.nabla i.val :=
  (DirectSum.component K _ d.cartanFamily.coefficient i).comp
    ((d.sectionSupport _).subtype.comp (d.jointSections h m q).toLinearMap)

theorem jointRead_apply (m : ℤ) (q : ℕ) (i : d.Λ) (x : d.orderHeightGrade h m q) :
    d.jointRead h m q i x = (d.extRows h).sectionsAt m (d.jointComparison h m q x).val i := rfl

theorem jointRead_induced (m : ℤ) (q : ℕ) (i : (d.orderLabels h).jointRow m q)
    (x : d.orderHeightGrade h m q) :
    d.jointRead h m q i.val x = d.jointInduced h m q x i := rfl

theorem jointRead_outside (m : ℤ) (q : ℕ) (i : d.Λ)
    (hi : i ∉ (d.orderLabels h).jointRow m q) : d.jointRead h m q i = 0 :=
  LinearMap.ext fun x => (d.mem_sectionSupport _ _).mp (d.jointSections h m q x).property i hi

theorem jointRead_test (m : ℤ) (q : ℕ) (V : G.Representation (d.orderHeightGrade h m q))
    (hc : ∀ g x, (d.extHeightRep h m).onPoints g (d.jointComparison h m q x).val =
        (d.jointComparison h m q (V.onPoints g x)).val) (i : d.Λ) :
    Representation.TestMap V (Induced.rep (G.separating_of_smooth h.smooth) d.weights i.val)
      (d.jointRead h m q i) := by
  have hd := G.separating_of_smooth h.smooth
  apply (Representation.intertwines_test _ _ _).mp
  apply (Representation.intertwines_points hd _ _ _).mpr
  intro g x
  erw [Induced.onPoints,d.jointRead_apply,d.jointRead_apply]
  exact ((d.extHeight_action h m).sections (d.extRows h) g (d.jointComparison h m q x).val i).symm.trans
    (congrArg (fun w => (d.extRows h).sectionsAt m w i) (hc g x))

set_option maxHeartbeats 650000 in
theorem jointComparison_rational (m : ℤ) (q : ℕ) :
    ∃ (U : G.Representation (d.orderInHeight h m q))
      (V : G.Representation (d.orderHeightGrade h m q))
      (W : G.Representation (d.degreeInHeight h m q)),
      Representation.TestMap U (d.tateHeightRep h m) (d.orderInHeight h m q).subtype ∧
      Representation.TestMap U V (d.orderHeightClass h m q) ∧
      Representation.TestMap W (d.extHeightRep h m) (d.degreeInHeight h m q).subtype ∧
      Representation.TestMap V W (d.jointComparison h m q).toLinearMap ∧
      Representation.TestMap W V (d.jointComparison h m q).symm.toLinearMap ∧
      ∀ i : d.Λ, Representation.TestMap V
        (Induced.rep (G.separating_of_smooth h.smooth) d.weights i.val) (d.jointRead h m q i) := by
  have hd := G.separating_of_smooth h.smooth
  obtain ⟨U,V,W,hu,hv,hw,he,hj,hc⟩ := Representation.identified_quotient hd
    (d.tateHeightRep h m) (d.extHeightRep h m) (d.orderInHeight h m q) (d.degreeInHeight h m q)
    (d.orderHeightClass h m q) (d.jointComparison h m q) (d.orderHeightClass_surjective h m q)
    (d.orderInHeight_stable h m q) (d.jointComparison_act h m q)
  exact ⟨U,V,W,hu,hv,hw,he,hj,d.jointRead_test h m q V hc⟩

end CharTwo.AffineGroup.Flag.Data
