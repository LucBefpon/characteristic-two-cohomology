import PhaseTwo.TraceConstruction

/-!
# Theorem C, simultaneous compatible Frobenius splitting

The two maps live on the actual subalgebras of Lie algebra invariants.
Each preserves the restriction ideal of every stable reduced closed
subscheme. The maps can be chosen to correspond under Theorem A.
-/
namespace PhaseTwo
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B] {G : AffineGroup K A}

/-- A single Frobenius splitting on the Lie invariants. The ideals of
closed subsets are taken in the original coordinate algebra. -/
structure RestrictionSplitting (Y : G.AlgebraAction B)
    (S : ↥Y.lieInvariants →+ ↥Y.lieInvariants) : Prop where
  one : S 1 = 1
  linear : ∀ x y, S (x^2*y) = x*S y
  preserves : ∀ I : Ideal B, I.IsRadical → (∀ g, ∀ x ∈ I, Y.act g x ∈ I) →
    ∀ x : Y.lieInvariants, x.val ∈ I → (S x).val ∈ I

theorem RestrictionSplitting.kernel {Y : G.AlgebraAction B} {S} (h : RestrictionSplitting Y S)
    [IsReduced R] {Z : G.AlgebraAction R} {f : B →ₐ[K] R} (hf : Y.Equivariant Z f)
    (x : Y.lieInvariants) (hx : f x.val = 0) : f (S x).val = 0 := by
  apply h.preserves (RingHom.ker f.toRingHom) _ _ x hx
  · rintro b ⟨k,hk⟩
    change f (b^k) = 0 at hk
    rw [map_pow] at hk
    exact IsNilpotent.eq_zero ⟨k,hk⟩
  intro g b hb
  change f (Y.act g b) = 0
  change f b = 0 at hb
  rw [← Equivariant.on_act hf,hb,map_zero]

theorem Trace.Common.transfer {X : G.AlgebraAction R} {S} (h : Trace.Common X S)
    (Y : G.AlgebraAction B) (e : R ≃+* Y.lieInvariants)
    (he : ∀ (g : G.Point K) x, (e (X.act g x)).val = Y.act g (e x).val) :
    ∃ T, RestrictionSplitting Y T ∧ ∀ x, T (e x) = e (S x) := by
  let T := e.toAddEquiv.toAddMonoidHom.comp (S.comp e.symm.toAddEquiv.toAddMonoidHom)
  have ht (x : R) : T (e x) = e (S x) := by
    change e (S (e.symm (e x))) = _
    rw [RingEquiv.symm_apply_apply]
  refine ⟨T,⟨?_,?_,?_⟩,ht⟩
  · simpa only [map_one,h.one] using ht 1
  · intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [← map_pow,← map_mul,ht,ht,h.linear.square,map_mul]
  intro I hi hs x hx
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [ht]
  let f := Y.lieInvariants.val.toRingHom.comp e.toRingHom
  have hr : (I.comap f).IsRadical := by
    rintro b ⟨k,hk⟩
    change f (b^k) ∈ I at hk
    rw [map_pow] at hk
    exact hi ⟨k,hk⟩
  exact h.stable _ hr (fun g b hb => show (e (X.act g b)).val ∈ I by
    rw [he];exact hs g _ hb) x hx

variable [CharP K 2] [Algebra.FiniteType K A]

def coneEvalLie (red : G.Reductive) : G.FirstExt ≃ₐ[K] (G.coneAction red.smooth).lieInvariants :=
  red.extEvaluation.trans (Subalgebra.equivOfEq _ _ (G.coneAction red.smooth).first_eq_lie)

def groupEvalLie (red : G.Reductive) :
    G.T ≃ₐ[K] (G.involutionAction red.smooth).lieInvariants :=
  red.tateEvaluation.trans (Subalgebra.equivOfEq _ _ (G.involutionAction red.smooth).first_eq_lie)

theorem coneEvalLie_act (red : G.Reductive) (g : G.Point K) (x : G.FirstExt) :
    (coneEvalLie red (G.extAction.act g x)).val = (G.coneAction red.smooth).act g
      (coneEvalLie red x).val := by
  obtain ⟨Y,hY,e⟩ := red.extEvaluation_rational
  change (red.extEvaluation (G.extAction.act g x)).val =
    (G.coneAction red.smooth).act g (red.extEvaluation x).val
  rw [← e.act]
  exact (Equivariant.on_act hY g _).symm

theorem groupEvalLie_act (red : G.Reductive) (g : G.Point K) (x : G.T) :
    (groupEvalLie red (G.tateAction.act g x)).val = (G.involutionAction red.smooth).act g
      (groupEvalLie red x).val :=
  (Equivariant.on_act (G.evalT_rational red.smooth) g x).symm

theorem theoremC_splitting [IsAlgClosed K] (red : G.Reductive) :
    ∃ S T, RestrictionSplitting (G.coneAction red.smooth) S ∧
      RestrictionSplitting (G.involutionAction red.smooth) T ∧
      ∀ x : G.FirstExt, T (groupEvalLie red (splitting red x)) =
        groupEvalLie red (splitting red ((coneEvalLie red).symm (S (coneEvalLie red x)))) := by
  obtain ⟨U,h⟩ := Trace.untwisted red
  let e := (Untwist.of K G.T).symm
  have he (g : G.Point K) (x : Untwist K G.T) :
      e ((G.tateUntwist red.smooth).act g x) = G.tateAction.act g (e x) := by
    unfold tateUntwist
    rw [AlgebraAction.untwist_act]
    rfl
  let f := (splitting red).symm
  have hf (g : G.Point K) (x : G.T) :
      f (G.tateAction.act g x) = G.extAction.act g (f x) :=
    (Equivariant.on_act (splitting_spec red).equivariant.2 g x).symm
  obtain ⟨T,hT,ht⟩ := h.transfer (G.involutionAction red.smooth)
    (e.trans (groupEvalLie red).toRingEquiv) (fun g x => by
      change (groupEvalLie red (e ((G.tateUntwist red.smooth).act g x))).val =
        (G.involutionAction red.smooth).act g (groupEvalLie red (e x)).val
      rw [he,groupEvalLie_act])
  obtain ⟨S,hS,hs⟩ := h.transfer (G.coneAction red.smooth)
    (e.trans (f.trans (coneEvalLie red)).toRingEquiv) (fun g x => by
      change (coneEvalLie red (f (e ((G.tateUntwist red.smooth).act g x)))).val =
        (G.coneAction red.smooth).act g (coneEvalLie red (f (e x))).val
      rw [he,hf,coneEvalLie_act])
  refine ⟨S,T,hS,hT,fun x => ?_⟩
  let y := Untwist.of K G.T (splitting red x)
  have ht' : T (groupEvalLie red (splitting red x)) = groupEvalLie red (e (U y)) := ht y
  have hs' : S (coneEvalLie red ((splitting red).symm (splitting red x))) =
      coneEvalLie red ((splitting red).symm (e (U y))) := hs y
  rw [AlgEquiv.symm_apply_apply] at hs'
  rw [ht',hs',AlgEquiv.symm_apply_apply,AlgEquiv.apply_symm_apply]

end
end PhaseTwo
