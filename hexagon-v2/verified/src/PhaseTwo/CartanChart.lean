import PhaseTwo.CartanProjectScalar
import PhaseTwo.GaloisBlockLabel

/-!
# Cartan coordinates on the actual extension of scalars

Use the original action to track the ground field and the action of the
twisted group for the eigenvalues. Smoothness reflects equivariance of
linear maps across the relative Frobenius.
-/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing R] [Algebra K R]

theorem twist_iff [Algebra.FiniteType K A] {X : G.AlgebraAction R}
    {U : G.frobeniusTwist.AlgebraAction R} (sm : G.Smooth)
    (h : X.Over U G.relativeFrobenius (AlgHom.id K R)) (T : Module.End K R) :
    U.rep.Intertwines U.rep T ↔ X.rep.Intertwines X.rep T := by
  rw [Bar.FiniteGroup.intertwines_all,Bar.FiniteGroup.intertwines_all]
  constructor
  · intro he v x
    rw [← FrobeniusAction.dual_action h,← FrobeniusAction.dual_action h,he]
  intro he v x
  obtain ⟨v,rfl⟩ := G.relativeFrobenius.dual_surjective (G.relativeFrobenius_injective sm) v
  rw [FrobeniusAction.dual_action h,FrobeniusAction.dual_action h,he]

omit [CharP K 2]
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
open HeightField

structure Chart (X : G.AlgebraAction R) (J : ℤ → Submodule K R) (P : ℕ → Submodule K R)
    (d : F.Data) where
  twist : (G.extendField E).frobeniusTwist.AlgebraAction (E ⊗[K] R)
  factor : (action E X).Over twist (G.extendField E).relativeFrobenius (AlgHom.id E _)
  iso : Isomorphism d twist (fun m => (J m).baseChange E) (fun q => (P q).baseChange E)

namespace Chart
variable (u : Chart X J P d)
variable [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist} (hs : UpperField.Matches F σ)

include red in
theorem equivariant (i : d.Λ) :
    (action E X).rep.Intertwines (action E X).rep (project u.iso i) :=
  (twist_iff (red.extendField E).smooth u.factor _).mp (rational u.iso i)

include red hs in
theorem diagonal (τ : E ≃ₐ[K] E) (i j : d.Λ) :
    ∃ c : E, (project u.iso j).comp (GaloisAction.conjugate τ (project u.iso i)) =
      c • project u.iso j := by
  obtain ⟨c,hc⟩ := (diagonal_iff u.iso (red.extendField E) hs
    (GaloisAction.conjugate τ (project u.iso i))).mp
    ⟨(twist_iff (red.extendField E).smooth u.factor _).mpr
      (GaloisAction.conjugate_intertwines τ X (u.equivariant red i)),
      fun m => GaloisAction.conjugate_preserves τ (J m) (height u.iso i m)⟩
  exact ⟨c j,hc j⟩

def system (hs : UpperField.Matches F σ) : GaloisBlock.System K E R d.Λ where
  pr := project u.iso
  idem := idempotent u.iso
  disjoint := disjoint u.iso
  nonzero := nonzero u.iso (red.extendField E) hs
  separate := separate u.iso
  finite := support u.iso
  diagonal := u.diagonal red hs

end Chart
end
end PhaseTwo.WeightBlock
