import FrobBridgeOperators
import QuotAtlasAmbient

/-! The operators on the untwists, viewed on the actual subalgebras of
Lie invariants. In particular the same ambient choices preserve every
restriction ideal in the sense of PhaseTwo.RestrictionSplitting. -/
namespace FrobBridge
open Char2Atlas QuotAtlas CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit PhaseTwo PhaseTwo.ManuscriptEmbedding Space
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 145000

variable {K A B R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    (Y : G.AlgebraAction B) (C : Untwist K Y.firstInvariants →+ Untwist K Y.firstInvariants)

def lieComparison : Untwist K Y.firstInvariants ≃+* Y.lieInvariants :=
  (Untwist.of K Y.firstInvariants).symm.trans (Subalgebra.equivOfEq _ _ Y.first_eq_lie).toRingEquiv

def lieOperator : Y.lieInvariants →+ Y.lieInvariants :=
  let e := lieComparison Y
  e.toAddEquiv.toAddMonoidHom.comp (C.comp e.symm.toAddEquiv.toAddMonoidHom)

theorem lieOperator_apply (a : Untwist K Y.firstInvariants) :
    lieOperator Y C (lieComparison Y a) = lieComparison Y (C a) := by
  change lieComparison Y (C ((lieComparison Y).symm (lieComparison Y a))) = _
  rw [RingEquiv.symm_apply_apply]

theorem lieOperator_restrict {Z : G.AlgebraAction R} {π : B →ₐ[K] R}
    (he : Y.Equivariant Z π) {V : Untwist K Z.firstInvariants →+ Untwist K Z.firstInvariants}
    (h : ∀ t, V (restrictionM he t) = restrictionM he (C t))
    (a : Y.lieInvariants) :
    (lieOperator Z V (lieComparison Z (restrictionM he ((lieComparison Y).symm a)))).val =
      π (lieOperator Y C a).val := by
  obtain ⟨b,rfl⟩ := (lieComparison Y).surjective a
  rw [RingEquiv.symm_apply_apply,lieOperator_apply,h,lieOperator_apply]
  rfl

variable [IsAlgClosed K] {s : G.Smooth}

theorem lieOperator_splits (h : OnCharts d (firstUntwist Y s) C) :
    RestrictionSplitting Y (lieOperator Y C) := by
  have he (g : G.Point K) (a : Untwist K Y.firstInvariants) :
      (lieComparison Y ((firstUntwist Y s).act g a)).val = Y.act g (lieComparison Y a).val := by
    unfold firstUntwist
    rw [untwist_act]
    exact (Equivariant.on_act (first_equivariant Y s) g a.val).symm
  obtain ⟨T,ht,hT⟩ := h.common.transfer Y (lieComparison Y) he
  have eq : lieOperator Y C = T := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨b,rfl⟩ := (lieComparison Y).surjective a
    exact (lieOperator_apply Y C b).trans (hT b).symm
  exact eq.symm ▸ ht

variable (E : Type) [Field E] [Algebra K E] [Algebra (Untwist K Y.firstInvariants) E]
    [IsScalarTower K (Untwist K Y.firstInvariants) E]
    [IsFractionRing (Untwist K Y.firstInvariants) E]

def lieSection : Y.lieInvariants →+* (spectrum K (Untwist K Y.firstInvariants) E).obj ⊤ :=
  (baseOn (Base.regular K (Untwist K Y.firstInvariants) E) le_rfl).toRingHom.comp
    (lieComparison Y).symm.toRingHom

theorem lieOperator_global (b : Base.Splits d (firstUntwist Y s) C) (a : Y.lieInvariants) :
    sectionsOf (baseEquiv K _ E (onSpec b E)) ⊤ (lieSection Y E a) =
      lieSection Y E (lieOperator Y C a) := by
  let := Base.localRings K (Untwist K Y.firstInvariants) E
  obtain ⟨_,_,_,h⟩ := onSpec_spec b E
  obtain ⟨z,rfl⟩ := (lieComparison Y).surjective a
  rw [lieOperator_apply]
  change (onSpec b E).app ⊤ (baseOn (Base.regular K (Untwist K Y.firstInvariants) E)
    le_rfl ((lieComparison Y).symm (lieComparison Y z))) =
    baseOn (Base.regular K (Untwist K Y.firstInvariants) E) le_rfl
      ((lieComparison Y).symm (lieComparison Y (C z)))
  rw [RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply]
  exact h.base z

omit [IsAlgClosed K] in
/-- The correspondence in PhaseTwo.theoremC_splitting for these
particular operators, without changing either witness. -/
theorem lie_pair (red : G.Reductive) {U : Untwist K G.T →+ Untwist K G.T}
    {P : Untwist K (G.coneAction red.smooth).firstInvariants →+
      Untwist K (G.coneAction red.smooth).firstInvariants}
    {Q : Untwist K (G.involutionAction red.smooth).firstInvariants →+
      Untwist K (G.involutionAction red.smooth).firstInvariants}
    (hp : ∀ a, P (coneV red a) = coneV red (U a))
    (hq : ∀ a, Q (involutionV red a) = involutionV red (U a)) (x : G.FirstExt) :
    lieOperator (G.involutionAction red.smooth) Q (groupEvalLie red (splitting red x)) =
      groupEvalLie red (splitting red ((coneEvalLie red).symm
        (lieOperator (G.coneAction red.smooth) P (coneEvalLie red x)))) := by
  have hn (a : Untwist K G.T) :
      lieComparison (G.coneAction red.smooth) (coneV red a) =
        coneEvalLie red ((splitting red).symm a.val) :=
    Subtype.ext (congrArg (fun t : (G.coneAction red.smooth).firstInvariants => t.val)
      (coneV_apply red a))
  have hi (a : Untwist K G.T) :
      lieComparison (G.involutionAction red.smooth) (involutionV red a) =
        groupEvalLie red a.val := rfl
  let z := Untwist.of K G.T (splitting red x)
  have hn' : lieComparison (G.coneAction red.smooth) (coneV red z) = coneEvalLie red x :=
    (hn z).trans (congrArg (coneEvalLie red) ((splitting red).symm_apply_apply x))
  have hi' : lieComparison (G.involutionAction red.smooth) (involutionV red z) =
      groupEvalLie red (splitting red x) := hi z
  rw [← hn',← hi',lieOperator_apply,lieOperator_apply,hp,hq,hi,hn,
    AlgEquiv.symm_apply_apply,AlgEquiv.apply_symm_apply]

#print axioms lie_pair
#print axioms lieOperator_apply
#print axioms lieOperator_restrict
#print axioms lieOperator_splits
#print axioms lieOperator_global

end
end FrobBridge
