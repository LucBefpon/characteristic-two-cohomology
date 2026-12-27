import PhaseTwo.OrbitFieldStarTower
import PhaseTwo.OrbitFieldStarField

/-! The based action already used in Theorem B acts on the marked sets of the iterated model. -/
namespace PhaseTwo.OrbitFieldStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Highest CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open OrbitField OrbitFieldLabels Orbit
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 890000
variable {K A L : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType K A]
    (red : G.Reductive)
open OrbitFieldMarkedPair
variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    {F : (G.extendField L).Flag} (d : F.Data)
    {P : ((G.extendField E).extendField L).Flag} (b : P.Data)
variable [CharP K 2] [CharP E 2] {σ : L ≃ₐ[K] L} {τ : E ≃ₐ[K] E}
    (h : ∀ c, σ (algebraMap E L c) = algebraMap E L (τ c))
    (I : coneClosures (red.extendField E))

/-- The face index of an E-label measured in an arbitrary geometric chart. -/
def iterated : coneClosures (red.extendField E) ↪o Finset P.P :=
  (coneBase (red.extendField E) L).trans (mark (red.extendField E) b)

include h in
theorem iterated_move (a : P.P) :
    CartanStar.based red P σ a ∈ iterated red b ((coneLabels red E).move τ I) ↔
    a ∈ iterated red b I := by
  let F := (G.towerIso E L).reverse.moveFlag P
  obtain ⟨d⟩ := F.data_exists (red.extendField L)
  have h' := tower_mark red d b ((coneLabels red E).move τ I) (CartanStar.based red P σ a)
  rw [tower_star,← coneExtend_move red L E h,move_mark] at h'
  exact h'.symm.trans (tower_mark red d b I a)

include h in
theorem iterated_stabilizer :
    (coneLabels red E).move τ I = I ↔
      (iterated red b I).image (CartanStar.based red P σ) = iterated red b I := by
  have e : (iterated red b I).image (CartanStar.based red P σ) =
      iterated red b ((coneLabels red E).move τ I) := by
    ext v
    obtain ⟨v,rfl⟩ := (CartanStar.based red P σ).surjective v
    rw [iterated_move red b h,Finset.mem_image]
    exact ⟨fun ⟨u,hu,he⟩ => (CartanStar.based red P σ).injective he ▸ hu,fun hv => ⟨_,hv,rfl⟩⟩
  rw [e]
  exact (iterated red b).injective.eq_iff.symm

theorem iterated_defined [FiniteDimensional K E] [IsGalois K E] (M : IntermediateField K E) :
    (∃ J, coneExtend red E M J = I) ↔
      ∀ τ ∈ M.fixingSubgroup, ∀ σ : L ≃ₐ[K] L,
        (∀ c, σ (algebraMap E L c) = algebraMap E L (τ c)) →
        (iterated red b I).image (CartanStar.based red P σ) = iterated red b I := by
  rw [cone_defined_iff,LabelAction.field_le_iff]
  constructor
  · exact fun e τ hτ _ h => (iterated_stabilizer red b h I).mp (e τ hτ)
  intro e τ hτ
  obtain ⟨σ,h⟩ := AutoLift.exists_lift L τ
  exact (iterated_stabilizer red b h I).mpr (e τ hτ σ h)

end
end PhaseTwo.OrbitFieldStar
