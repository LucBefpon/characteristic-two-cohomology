import PhaseTwo.ManuscriptUnion
import PhaseTwo.ManuscriptOrbitTangent

/-!
# Proposition 8.4 on the full rings of Lie invariants

Identify the subalgebras used for the tangent calculation by equality in
the coordinate rings. This applies to any compatible actions on the two
quotients. Their existence is included.
-/
namespace PhaseTwo.ManuscriptUnion
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.Symbol
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.FaceAndDoubleRees
open PhaseTwo.Orbit PhaseTwo.ManuscriptOrbit
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}

theorem image_eq_map {U : Subalgebra K B} (e : R ≃ₐ[K] U)
    (a : R →ₐ[K] B) (h : ∀ x, a x = (e x).val) (q : B →ₐ[K] C) :
    (q.comp a).range = U.map q := by
  ext y
  rw [AlgHom.mem_range,Subalgebra.mem_map]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(e x).property,congrArg q (h x).symm⟩
  rintro ⟨b,hb,rfl⟩
  obtain ⟨x,hx⟩ := e.surjective ⟨b,hb⟩
  exact ⟨x,congrArg q ((h x).trans (congrArg Subtype.val hx))⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) {I : Ideal G.Involutions} (h : Stable I)

include h

theorem group_image :
    (∃ Y : G.AlgebraAction (kZ I),
      (G.involutionAction red.smooth).Equivariant Y (Ideal.Quotient.mkₐ K I)) ∧
    ∀ Y : G.AlgebraAction (kZ I),
      (G.involutionAction red.smooth).Equivariant Y (Ideal.Quotient.mkₐ K I) →
      AZ I = Y.lieInvariants := by
  obtain ⟨he,hq⟩ := (restriction red).2 I h.radical (by
    intro g a ha
    rw [G.involution_act]
    exact (show a ∈ I.comap (actI g).toRingHom from (h.invariant g).symm ▸ ha))
  refine ⟨he,fun Y hY => ?_⟩
  rw [← hq Y hY]
  exact image_eq_map (groupEvalLie red) G.evalT (evalT_eq_tateEvaluation red) _

theorem cone_image :
    let J := psiIdeal red (splitting red) I
    (∃ X : G.AlgebraAction (G.Cone ⧸ J),
      (G.coneAction red.smooth).Equivariant X (Ideal.Quotient.mkₐ K J)) ∧
    ∀ X : G.AlgebraAction (G.Cone ⧸ J),
      (G.coneAction red.smooth).Equivariant X (Ideal.Quotient.mkₐ K J) →
      AZ₀ red (splitting red) I = X.lieInvariants := by
  have hJ := psiIdeal_G_stable red (splitting_spec red).equivariant h.invariant
  obtain ⟨he,hq⟩ := (restriction red).1 _ (psiIdeal_isRadical red (splitting red) h.radical) (by
    intro g a ha
    rw [G.cone_act]
    exact (show a ∈ (psiIdeal red (splitting red) I).comap (actN g).toRingHom from
      (hJ g).symm ▸ ha))
  refine ⟨he,fun X hX => ?_⟩
  rw [← hq X hX]
  exact image_eq_map (coneEvalLie red) (evalExt red) (fun _ => rfl) _

/-- The two equalities identify both ends of the splitting with the
actual invariants. The last equality is in the ambient polynomial ring. -/
theorem symbols :
    let J := psiIdeal red (splitting red) I
    ∃ (X : G.AlgebraAction (G.Cone ⧸ J)) (Y : G.AlgebraAction (kZ I)),
      (G.coneAction red.smooth).Equivariant X (Ideal.Quotient.mkₐ K J) ∧
      (G.involutionAction red.smooth).Equivariant Y (Ideal.Quotient.mkₐ K I) ∧
      AZ₀ red (splitting red) I = X.lieInvariants ∧ AZ I = Y.lieInvariants ∧
      (∀ a, phiZ red (splitting red) h.radical (toAZ₀ red (splitting red) I a) =
        toAZ I (splitting red a)) ∧
      (∀ q z, z ∈ FZ I q ↔ z.val ∈ (nZ I)^q) ∧
      Nonempty (Gr (FZ I) ≃ₐ[K] AZ₀ red (splitting red) I) ∧
      (∀ x : Gr (adic (nZ I)), IsNilpotent x → x^2 = 0) ∧
      (RingHom.ker (initialMap G I).toRingHom).radical = J.comap G.polyD.restrict.toRingHom := by
  obtain ⟨⟨X,hX⟩,hx⟩ := cone_image red h
  obtain ⟨⟨Y,hY⟩,hy⟩ := group_image red h
  exact ⟨X,Y,hX,hY,hx X hX,hy Y hY,phiZ_toAZ₀ red _ _,h.order_iff red,
    ⟨h.symbols red⟩,fun _ => h.nilpotent red,h.embedded red⟩

end
end PhaseTwo.ManuscriptUnion
