import CharTwo.SymbolBiOrderAction
import CharTwo.SymbolBiOrderRows

/-! # The two filtrations agree under the actual symbol comparison -/

noncomputable section
namespace CharTwo.AffineGroup.Representation
set_option autoImplicit false
variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {G : AffineGroup K A}

theorem stable_iso (hd : G.separating) {R : G.Representation M} {S : G.Representation N}
    {P : Submodule K M} {Q : Submodule K N}
    (hp : Symbol.Weights.Stable R.onPoints P) (hq : Symbol.Weights.Stable S.onPoints Q)
    (f : M ≃ₗ[K] N) (h : P.map f.toLinearMap = Q)
    (hf : ∀ g x, S.onPoints g (f x) = f (R.onPoints g x)) :
    ∃ (X : G.Representation P) (Y : G.Representation Q),
      TestMap X R P.subtype ∧ TestMap Y S Q.subtype ∧
      TestMap X Y (f.ofSubmodules P Q h).toLinearMap ∧
      TestMap Y X (f.ofSubmodules P Q h).symm.toLinearMap := by
  obtain ⟨X,_,hx,px⟩ := stable_rep hd hp
  obtain ⟨Y,_,hy,py⟩ := stable_rep hd hq
  let e := f.ofSubmodules P Q h
  have act (g : G.Point K) (x : P) : Y.onPoints g (e x) = e (X.onPoints g x) := by
    apply Subtype.ext
    rw [py]
    change S.onPoints g (f x.val) = f (X.onPoints g x).val
    rw [px,hf]
  refine ⟨X,Y,hx,hy,(intertwines_test _ _ _).mp
    ((intertwines_points hd _ _ _).mpr act),
    (intertwines_test _ _ _).mp
    ((intertwines_points hd _ _ _).mpr fun g y => ?_)⟩
  apply e.injective
  change e (X.onPoints g (e.symm y)) = e (e.symm (Y.onPoints g y))
  rw [← act,e.apply_symm_apply,e.apply_symm_apply]

end CharTwo.AffineGroup.Representation

namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)

abbrev tateLevel (m : ℤ) := d.W (G.tateUntwist h.smooth).rep m
abbrev extLevel (m : ℤ) := d.W (G.extUntwist h.smooth).rep m

theorem bifiltration_size (m : ℤ) :
    Module.Finite K (d.tateLevel h m) ∧ Module.Finite K (d.extLevel h m) ∧
    Module.finrank K (d.tateLevel h m) = Module.finrank K (d.extLevel h m) := by
  obtain ⟨t,_⟩ := (d.weights_and_degrees h).tate.height
  obtain ⟨e,_⟩ := d.ext_graded h
  have hex := (d.index_geometry h).2
  have hf : d.FiniteSections := (d.ext_character h).finite_sections
  obtain ⟨ht,htr⟩ := t.height_size hex hf m
  obtain ⟨he,her⟩ := e.height_size hex hf m
  exact ⟨ht,he,htr.trans her.symm⟩

theorem order_truncated (m : ℤ) :
    ∃ k, ∀ x ∈ d.tateLevel h m, x ∈ G.uOrder k → x = 0 := by
  let := (d.bifiltration_size h m).1
  exact h.splitSymbols.truncate _

theorem bifiltration_images (m : ℤ) :
    (⨆ q, h.splitSymbols.image (d.tateLevel h m) q) = d.extLevel h m ∧
    ∀ q, h.splitSymbols.image (d.tateLevel h m) q = G.uDegree q ⊓ d.extLevel h m := by
  obtain ⟨ht,he,hr⟩ := d.bifiltration_size h m
  apply h.splitSymbols.full _ _ hr
  rintro q _ ⟨x,hx,rfl⟩
  exact h.initialUntwist_height d m q x hx

/-- Every class of degree q and maximal weight height at most m is the
symbol of a class of order at least q with the same height bound. -/
theorem bifiltration_lift (m : ℤ) (q : ℕ) {y : Untwist K G.FirstExt}
    (hy : y ∈ G.uDegree q) (hm : y ∈ d.extLevel h m) :
    ∃ x : G.uOrder q, x.val ∈ d.tateLevel h m ∧ h.initialUntwist q x = y := by
  change y ∈ h.splitSymbols.image (d.tateLevel h m) q
  rw [(d.bifiltration_images h m).2]
  exact ⟨hy,hm⟩

/-- The associated graded of the indicated height subspace, in the literal
direct sum of the successive order quotients. -/
def grOrderOfHeight (m : ℤ) : Submodule K (Untwist K G.OrderSum) :=
  ⨆ q : ℕ, Submodule.span K {z | ∃ x : G.uOrder q, x.val ∈ d.tateLevel h m ∧
    Untwist.of K _ (G.orderTerm q x.val.val x.property) = z}

/-- Equation (bifiltration) with the given comparison, without choosing a
splitting of either filtration in the statement. -/
theorem bifiltration (m : ℤ) :
    (d.grOrderOfHeight h m).map (Untwist.equiv h.orderSumSymbol).toLinearMap =
      d.extLevel h m := by
  rw [grOrderOfHeight,Submodule.map_iSup,← (d.bifiltration_images h m).1]
  apply iSup_congr
  intro q
  rw [Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact Submodule.subset_span ⟨_,⟨x,hx,rfl⟩,rfl⟩

theorem bifiltration_source (m : ℤ) :
    d.grOrderOfHeight h m = d.W h.orderUntwist.rep m := by
  ext x
  rw [← h.untwistOrderSymbol.level d m x]
  change x ∈ d.grOrderOfHeight h m ↔ _ ∈ d.extLevel h m
  rw [← d.bifiltration h m]
  exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨y,hy,he⟩ =>
    (Untwist.equiv h.orderSumSymbol).injective he ▸ hy⟩

/-- Restriction of the comparison to each height stage. -/
def bifiltrationEquiv (m : ℤ) : d.grOrderOfHeight h m ≃ₗ[K] d.extLevel h m :=
  (Untwist.equiv h.orderSumSymbol).toLinearEquiv.ofSubmodules _ _ (d.bifiltration h m)

theorem bifiltration_rational (m : ℤ) :
    ∃ (X : G.Representation (d.grOrderOfHeight h m)) (Y : G.Representation (d.extLevel h m)),
      Representation.TestMap X h.orderUntwist.rep (d.grOrderOfHeight h m).subtype ∧
      Representation.TestMap Y (G.extUntwist h.smooth).rep (d.extLevel h m).subtype ∧
      Representation.TestMap X Y (d.bifiltrationEquiv h m).toLinearMap ∧
      Representation.TestMap Y X (d.bifiltrationEquiv h m).symm.toLinearMap := by
  apply Representation.stable_iso (G.separating_of_smooth h.smooth) _ _
    (Untwist.equiv h.orderSumSymbol).toLinearEquiv (d.bifiltration h m)
  · intro g x
    rw [AlgebraAction.act_rep,AlgebraAction.act_rep]
    exact h.untwistOrderSymbol.act g x
  · rw [d.bifiltration_source]
    exact (d.split _).level_stable m
  · exact (d.split _).level_stable m

end CharTwo.AffineGroup.Flag.Data
