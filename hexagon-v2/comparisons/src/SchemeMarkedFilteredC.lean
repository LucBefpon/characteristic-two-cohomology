import SchemeMarkedTransfer

/-!
# Simultaneous descent at the actual vertices

The same local isomorphism determined by the ambient restrictions
preserves order measured in the ordinary local rings. On associated
gradeds its inverse is the restriction of the ordinary cone reduction.
-/
namespace SchemeMarked
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.Extension.TangentAndRees
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity PhaseTwo.Spectrum
open PhaseTwo.Manuscript.Local.Germ IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) (x : Null G)

abbrev InvariantEquiv :=
  Stalk ((lieOrigin red x).comp (lieRing red x).val) ≃ₐ[K]
    Stalk ((groupOne red x).comp (groupRing red x).val)

abbrev RestrictsAtVertex (E : InvariantEquiv red x) : Prop :=
  ∀ a : G.FirstExt, E (η (lieAtVertex red x) (fromExt red x a)) =
    η (groupAtVertex red x) (fromTate red x (PhaseTwo.splitting red a))

abbrev PreservesOrdinaryOrder (E : InvariantEquiv red x) : Prop :=
  ∀ q z, orderGerm (lieOrigin red x) (lieRing red x) z ∈
      maximalIdeal (Stalk (lieOrigin red x)) ^ q ↔
    orderGerm (groupOne red x) (groupRing red x) (E z) ∈
      maximalIdeal (Stalk (groupOne red x)) ^ q

abbrev PreservesSymbols (E : InvariantEquiv red x) : Prop :=
  ∃ H : ∀ q z, z ∈ lieOrder red x q ↔ E z ∈ groupOrder red x q,
    ∀ z : Gr (lieOrder red x),
      vertexReduction red x (orderInCone _ (groupRing red x) (group_ideal_eq red x)
        (CharTwo.Local.grCongr (lieOrder red x) (groupOrder red x) E H z)) =
        orderInCone _ (lieRing red x) (lie_ideal_eq red x) z

theorem theoremC_filtered_stalks :
    ∃! E : InvariantEquiv red x, RestrictsAtVertex red x E ∧
      PreservesOrdinaryOrder red x E ∧ PreservesSymbols red x E := by
  let e := (unique_restriction red x).exists.choose
  have he : RestrictedSplitting red x e := (unique_restriction red x).exists.choose_spec
  have hv : PrimeSpectrum.comap e.toRingHom (primeOf (groupAtVertex red x)) =
      primeOf (lieAtVertex red x) := by
    unfold lieAtVertex groupAtVertex
    rw [← pairOf_vertex he, pairOf_marks]
    rfl
  have hloc : ∃! E : InvariantEquiv red x,
      ∀ a, E (η (lieAtVertex red x) a) = η (groupAtVertex red x) (e a) :=
    localization_over_equiv e _ _ hv
  let E := hloc.exists.choose
  have heq : ∀ a, E (η (lieAtVertex red x) a) = η (groupAtVertex red x) (e a) :=
    hloc.exists.choose_spec
  have H := localized_strict (lie_ideal_eq red x) (group_ideal_eq red x) e (ordinary_strict he)
    E heq
  refine ⟨E, ⟨?_, ?_, H, transfer_square he E heq H⟩, ?_⟩
  · intro a
    rw [heq, he.ext_square]
  · intro q z
    have h := H q z
    rw [inducedOrder_eq _ _ (lie_ideal_eq red x),
      inducedOrder_eq _ _ (group_ideal_eq red x)] at h
    exact h
  · intro F hF
    refine hloc.unique ?_ heq
    intro b
    obtain ⟨a, rfl⟩ := fromExt_surj red x b
    rw [he.ext_square]
    exact hF.1 a

end
end SchemeMarked

#print axioms SchemeMarked.theoremC_filtered_stalks
