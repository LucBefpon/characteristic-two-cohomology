import PhaseTwo.CharacterStarAlgebra
import PhaseTwo.GroundCharacterSeries

/-! # Change of lattice on the full formal character series -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
open IsotypicStar FrobeniusAction HeightField HeightKernel
set_option autoImplicit false
set_option maxHeartbeats 780000

section
variable {P Q : Type} [AddCommGroup P] [Module ℤ P] [AddCommGroup Q] [Module ℤ Q]

def reindex (u : P ≃ₗ[ℤ] Q) : AddMonoidAlgebra ℤ P ≃ₐ[ℤ] AddMonoidAlgebra ℤ Q :=
  AddMonoidAlgebra.domCongr ℤ ℤ u.toAddEquiv

theorem reindex_coeff (u : P ≃ₗ[ℤ] Q) (c : AddMonoidAlgebra ℤ P) (a : P) :
    (reindex u c).coeff (u a) = c.coeff a := by
  rw [reindex,AddMonoidAlgebra.coeff_domCongr]
  exact congrArg c.coeff (u.symm_apply_apply a)

theorem reindex_eq (u : P ≃ₗ[ℤ] Q) {c : AddMonoidAlgebra ℤ P} {b : AddMonoidAlgebra ℤ Q}
    (h : ∀ a, b.coeff (u a) = c.coeff a) : reindex u c = b := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  obtain ⟨a,rfl⟩ := u.surjective a
  rw [reindex_coeff,h]

def mapSeries (u : P ≃ₗ[ℤ] Q) :
    Formal.Series (AddMonoidAlgebra ℤ P) →+* Formal.Series (AddMonoidAlgebra ℤ Q) :=
  MvPowerSeries.map (reindex u).toRingEquiv.toRingHom

abbrev full (c : ℕ → AddMonoidAlgebra ℤ P) :=
  Formal.sum c id Formal.locallyFinite_id

theorem series_eq (u : P ≃ₗ[ℤ] Q) {c : ℕ → AddMonoidAlgebra ℤ P} {b : ℕ → AddMonoidAlgebra ℤ Q}
    (h : ∀ q, reindex u (c q) = b q) : mapSeries u (full c) = full b := by
  apply Formal.ext
  intro q
  rw [mapSeries,MvPowerSeries.coeff_map,full,full,Formal.coefficient_id,Formal.coefficient_id]
  exact h q

end

variable {K A M E L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A}
    [Field E] [Algebra K E] [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    {V : H.frobeniusTwist.Representation M} {P : Submodule K M}
    {F : ((H.extendField E).extendField L).Flag}
variable [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A] (red : H.Reductive)
    {c : AddMonoidAlgebra ℤ F.P} (u : Realizes V P F c)
include u

theorem Realizes.fixed (σ : L ≃ₐ[K] L) : reindex (CartanStar.based red F σ) c = c :=
  reindex_eq _ (u.star red σ)

variable {D : Type} [Field D] [Algebra K D] [Algebra D L] [IsScalarTower K D L]
    {F' : ((H.extendField D).extendField L).Flag}
    {c' : AddMonoidAlgebra ℤ F'.P}

theorem Realizes.reindexing (v : Realizes V P F' c') :
    reindex (CartanStar.compareWeights red F F') c' = c :=
  reindex_eq _ (u.compare red v)

end
end PhaseTwo.CharacterStar
