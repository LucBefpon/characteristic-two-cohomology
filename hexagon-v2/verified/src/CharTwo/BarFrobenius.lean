import CharTwo.BarFrobeniusAction
import CharTwo.BarFrobeniusGroup
import CharTwo.CupAction

/-!
# Frobenius factorization of the two actions in Theorem A

The comparison with the coefficient condition includes existence and
uniqueness of a rational algebra action of the twist over the original
field. The pointwise factorization ranges over all test algebras.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (G : AffineGroup K A)

theorem relativeFrobenius_fiber {R : Type} [CommRing R] [Algebra K R] (g : G.Point R) :
    G.relativeFrobenius.point g = 1 ↔ ∃! x : G.firstGroup.Point R, G.firstInclusion.point x = g := by
  rw [G.relativeFrobenius_first]
  constructor
  · intro h
    let x : G.firstGroup.Point R := ⟨(G.firstPoints R).symm ⟨g,h⟩⟩
    refine ⟨x,rfl,?_⟩
    intro y hy
    apply Point.ext
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := G.π_surjective a
    exact congrArg (fun p : G.Point R => p.eval b) hy
  · rintro ⟨x,rfl,_⟩
    exact (G.firstPoints R x.eval).property

variable [Algebra.FiniteType K A]

namespace AlgebraAction
variable {G} (X : G.AlgebraAction B)

theorem frobenius_factor_iff (s : G.Smooth) :
    Representation.FactorsFrobenius X.rep ↔
      ∃! Y : G.frobeniusTwist.AlgebraAction B,
        X.Over Y G.relativeFrobenius (AlgHom.id K B) := by
  have hi := G.relativeFrobenius_injective s
  have h := X.factors_iff G.relativeFrobenius hi
  rw [G.relativeFrobenius_range] at h
  refine ⟨fun hX => ?_,fun hY => h.mpr hY.exists⟩
  obtain ⟨Y,hY⟩ := h.mp hX
  refine ⟨Y,hY,fun Z hZ => ?_⟩
  have he : Z.ρ = Y.ρ := by
    apply AlgHom.ext
    intro b
    apply liftRight_inj B _ hi
    rw [over_id_iff.mp hZ,over_id_iff.mp hY]
  cases Z
  cases Y
  congr

end AlgebraAction

/-- Both conjugation actions factor uniquely through relative Frobenius.
No perfectness, reductivity or algebraic closedness assumption is used. -/
theorem relativeFrobenius_actions (s : G.Smooth) :
    (∃! X : G.frobeniusTwist.AlgebraAction G.H,
      G.cupAction.Over X G.relativeFrobenius (AlgHom.id K G.H)) ∧
    (∃! Y : G.frobeniusTwist.AlgebraAction G.T,
      G.tateAction.Over Y G.relativeFrobenius (AlgHom.id K G.T)) :=
  ⟨(G.cupAction.frobenius_factor_iff s).mp (G.cup_factors s),
    (G.tateAction.frobenius_factor_iff s).mp (G.tate_factors s)⟩

end
end CharTwo.AffineGroup

#print axioms CharTwo.AffineGroup.relativeFrobenius_fiber
#print axioms CharTwo.AffineGroup.relativeFrobenius_injective
#print axioms CharTwo.AffineGroup.AlgebraAction.frobenius_factor_iff
#print axioms CharTwo.AffineGroup.relativeFrobenius_actions
