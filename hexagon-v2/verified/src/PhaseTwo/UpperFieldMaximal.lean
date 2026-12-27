import PhaseTwo.UpperFieldTwist
import PhaseTwo.HeightConjugateScalar
import CharTwo.SymbolSchemeMaximal
import CharTwo.Main

/-!
# Choosing a matching flag from an ordinary split maximal torus

The only maximality condition concerns the image of the given closed
torus after extension to an algebraically closed field.
-/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] {σ : (splitTorus K r).Hom G}

theorem asSplit_closed (hc : σ.ClosedImmersion) : (asSplit σ).ClosedImmersion := by
  refine ⟨fun S _ _ => hc.injective.comp ((torusCoordinates K r).points S).symm.injective,
    RingHom.ker σ.pull.toRingHom,fun S _ _ x => ?_⟩
  rw [← hc.points]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨p,rfl⟩
  exact ⟨_,congrArg σ.point (((torusCoordinates K r).points S).symm_apply_apply p)⟩

theorem parameter_onto (K : Type) [Field K] [Algebra K L] :
    Function.Surjective (parameter (L := L) (r := r) K) := by
  intro p
  obtain ⟨⟨f⟩,rfl⟩ := ((splitTorus K r).restrictPoint L L).symm.surjective p
  exact ⟨SplitMap.tuple f,by rw [parameter,SplitMap.eval_tuple]⟩

theorem geometric_torus (hc : σ.ClosedImmersion) [Infinite L] (t : TorusPoints L r) :
    (HeightConjugate.scalar_closed L (asSplit_closed hc)).torus.τ t =
      (σ.scalarExtension L).point (parameter K t) := by
  apply (G.restrictPoint L L).injective
  rw [SplitMap.ClosedImmersion.torus_ground,HeightConjugate.scalar_restrict,
    σ.scalarExtension_point L,parameter,MulEquiv.apply_symm_apply,asSplit_point]

def SplitMaximal (L : Type) [Field L] [Algebra K L] (σ : (splitTorus K r).Hom G) : Prop :=
  σ.ClosedImmersion ∧ ∀ {n : ℕ} (T : (G.extendField L).Torus n),
    ((σ.scalarExtension L).point (R := L)).range ≤ T.τ.range →
      T.τ.range = ((σ.scalarExtension L).point (R := L)).range

variable (h : SplitMaximal L σ) [IsAlgClosed L]

theorem SplitMaximal.image :
    (HeightConjugate.scalar_closed L (asSplit_closed h.1)).torus.τ.range =
      ((σ.scalarExtension L).point (R := L)).range := by
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,(geometric_torus h.1 t).symm⟩
  rintro ⟨p,rfl⟩
  obtain ⟨t,rfl⟩ := parameter_onto K p
  exact ⟨t,geometric_torus h.1 t⟩

theorem SplitMaximal.maximal :
    (HeightConjugate.scalar_closed L (asSplit_closed h.1)).torus.Maximal := by
  intro n T ht
  rw [h.image] at ht ⊢
  exact h.2 T ht

include h in
theorem SplitMaximal.schemeMaximal : (HeightConjugate.scalar L (asSplit σ)).Maximal :=
  (HeightConjugate.scalar_closed L (asSplit_closed h.1)).maximal_iff.mpr h.maximal

end PhaseTwo.UpperField
