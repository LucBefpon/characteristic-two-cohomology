import PhaseTwo.FrobeniusActionActionsOver

/-! # Filtered rational isomorphisms after passing to the Rees algebra and the quotient -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
open HeightField HeightGraded
variable {J : Increasing K R} {P : Increasing K S} {e : R ≃ₐ[K] S}

omit [CharP K 2] in
theorem reesMap_cancel {f : R →ₐ[K] S} {g : S →ₐ[K] R}
    (h : J.Preserves P f) (k : P.Preserves J g) (c : ∀ x, g (f x) = x) :
    k.reesMap.comp h.reesMap = AlgHom.id K J.rees := by
  apply AlgHom.ext
  intro z
  apply rees_ext
  intro m
  rw [AlgHom.comp_apply,k.coeff,h.coeff,c]
  rfl

def reesEquiv (h : J.Preserves P e.toAlgHom) (k : P.Preserves J e.symm.toAlgHom) :
    J.rees ≃ₐ[K] P.rees :=
  AlgEquiv.ofAlgHom h.reesMap k.reesMap
    (reesMap_cancel k h e.apply_symm_apply) (reesMap_cancel h k e.symm_apply_apply)

variable {X : G.AlgebraAction R} {Y : G.AlgebraAction S}
    {U : G.frobeniusTwist.AlgebraAction R} {V : G.frobeniusTwist.AlgebraAction S}
    [Algebra.FiniteType K A] (s : G.Smooth)
    (p : InducedActions J X U) (q : InducedActions P Y V)

include s
theorem actions_equivariant {f : R →ₐ[K] S}
    (hf : J.Preserves P f) (he : X.Equivariant Y f) :
    p.rees.Equivariant q.rees hf.reesMap ∧ p.gr.Equivariant q.gr hf.grMap ∧
      p.reesTwist.Equivariant q.reesTwist hf.reesMap ∧
      p.grTwist.Equivariant q.grTwist hf.grMap := by
  have h : Y.Over X (Hom.id G) f := he
  have t := actions_over hf h s q p
  rw [twist_id] at t
  exact t

theorem actions_iso (h : J.Preserves P e.toAlgHom) (k : P.Preserves J e.symm.toAlgHom)
    (he : RationalIso X Y e) :
    RationalIso p.rees q.rees (reesEquiv h k) ∧
      RationalIso p.gr q.gr (Increasing.grEquiv h k) ∧
      RationalIso p.reesTwist q.reesTwist (reesEquiv h k) ∧
      RationalIso p.grTwist q.grTwist (Increasing.grEquiv h k) := by
  obtain ⟨a,b,c,d⟩ := actions_equivariant s p q h he.forward
  obtain ⟨a',b',c',d'⟩ := actions_equivariant s q p k he.backward
  exact ⟨⟨a,a'⟩,⟨b,b'⟩,⟨c,c'⟩,⟨d,d'⟩⟩

end PhaseTwo.FrobeniusAction
