import CharTwo.SymbolBiOrderAction

/-! # Rationality of sums of subquotients under a prescribed comparison -/

noncomputable section
namespace CharTwo.AffineGroup.Representation
open scoped DirectSum
set_option autoImplicit false
variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {G : AffineGroup K A}

theorem transport_inverse (hd : G.separating) (X : G.Representation M) (Y : G.Representation N)
    (e : M ≃ₗ[K] N) (he : TestMap X Y e.toLinearMap) : TestMap Y X e.symm.toLinearMap := by
  apply (intertwines_test _ _ _).mp
  apply (intertwines_points hd _ _ _).mpr
  have h := (intertwines_points hd _ _ _).mp ((intertwines_test _ _ _).mpr he)
  intro g x
  apply e.injective
  change e (X.onPoints g (e.symm x)) = e (e.symm (Y.onPoints g x))
  rw [e.apply_symm_apply,← show Y.onPoints g (e (e.symm x)) =
    e (X.onPoints g (e.symm x)) from h g _,e.apply_symm_apply]

variable {ι : Type} [DecidableEq ι] (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  (X : G.Representation M) (Y : G.Representation N) (F : ι → Submodule K M)
  (p : ∀ i, F i →ₗ[K] V i) (e : (⨁ i, V i) ≃ₗ[K] N)

theorem sum_transfer (hd : G.separating) (surj : ∀ i, Function.Surjective (p i))
    (hs : ∀ i, Symbol.Weights.Stable X.onPoints (F i))
    (hp : ∀ i (g : G.Point K) (x : F i),
      Y.onPoints g (e (DirectSum.lof K ι V i (p i x))) =
      e (DirectSum.lof K ι V i (p i ⟨X.onPoints g x.val,hs i g x.val x.property⟩))) :
    ∃ Z : G.Representation (⨁ i, V i), QuotientAction V Z X F p ∧
      TestMap Z Y e.toLinearMap ∧ TestMap Y Z e.symm.toLinearMap := by
  obtain ⟨Z,hZ⟩ := induce Y e.toLinearMap e.injective
    (fun u x => by rw [LinearMap.range_eq_top.mpr e.surjective]; exact Submodule.mem_top)
  have hz := (intertwines_test _ _ _).mp hZ
  refine ⟨Z,quotientAction_of_terms V Z X F p surj ?_,hz,transport_inverse hd Z Y e hz⟩
  intro i x u
  obtain ⟨U,hU,_,hu⟩ := stable_rep hd (hs i)
  have h : U.Intertwines Z ((DirectSum.lof K ι V i).comp (p i)) := by
    apply (intertwines_points hd _ _ _).mpr
    intro g y
    apply e.injective
    have h' := (intertwines_points hd _ _ _).mp hZ g (DirectSum.lof K ι V i (p i y))
    exact h'.symm.trans ((hp i g y).trans (congrArg
      (fun w : F i => e (DirectSum.lof K ι V i (p i w))) (Subtype.ext (hu g y).symm)))
  have hu' : X.action u x.val = (U.action u x).val :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mp hU u x
  have hs' := stable_of_points hd X _ (hs i) x.property u
  exact ⟨hs',((Bar.FiniteGroup.intertwines_all _ _ _).mp h u x).trans
    (congrArg ((DirectSum.lof K ι V i).comp (p i)) (Subtype.ext hu'.symm))⟩

end CharTwo.AffineGroup.Representation
