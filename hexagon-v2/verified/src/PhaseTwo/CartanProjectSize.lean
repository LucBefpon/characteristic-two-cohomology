import PhaseTwo.CartanProjectScalar
import PhaseTwo.GroundCharacterNabla

/-! # The range of each projector and its geometric size -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {R : Type} [CommRing R] [Algebra K R]
    {X : G.frobeniusTwist.AlgebraAction R}
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (p : Isomorphism d X J P)

def rangeEquiv (i : d.Λ) : LinearMap.range (project p i) ≃ₗ[K] induced d i.val where
  toFun x := (family d).component i (p.equiv x.val)
  invFun y := ⟨p.equiv.symm ((family d).incl i y),_,of_single p i y⟩
  map_add' x y := by rw [Submodule.coe_add,map_add,map_add]; rfl
  map_smul' c x := by rw [Submodule.coe_smul,map_smul,map_smul]; rfl
  left_inv x := by
    obtain ⟨z,hz⟩ := x.property
    apply Subtype.ext
    change project p i x.val = x.val
    rw [← hz]
    exact LinearMap.congr_fun (idempotent p i) z
  right_inv y := by
    change (family d).component i (p.equiv (p.equiv.symm ((family d).incl i y))) = y
    rw [p.equiv.apply_symm_apply]
    exact (family d).component_incl i y

theorem rangeEquiv_apply (i : d.Λ) (x : LinearMap.range (project p i)) :
    (rangeEquiv p i x).val = read d i (p.equiv x.val) := rfl

variable [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist} (hs : UpperField.Matches F σ)
include red

theorem finite (i : d.Λ) : Module.Finite K (LinearMap.range (project p i)) := by
  let := GroundCharacter.sections_finite red d i
  exact Module.Finite.equiv (rangeEquiv p i).symm

include hs
open GroundCharacter in
theorem section_size (μ : F.P) :
    Module.finrank K (induced d μ) = Module.finrank L (d.nabla μ) := by
  suffices Module.finrank K (induced d μ) = Module.finrank L (⊤ : Submodule L (d.nabla μ)) by
    simpa using this
  refine square_rank red d μ _ _ ?_ ?_
  · intro f
    obtain ⟨x,hx,he⟩ := square_base hs red d μ f.val
    exact ⟨⟨x,hx⟩,he⟩
  intro x
  obtain ⟨f,hf⟩ := square_sections d μ x.property
  exact ⟨⟨f,Submodule.mem_top⟩,hf⟩

theorem size (i : d.Λ) :
    Module.finrank K (LinearMap.range (project p i)) = Module.finrank L (d.nabla i.val) :=
  (rangeEquiv p i).finrank_eq.trans (section_size red hs i.val)

end
end PhaseTwo.WeightBlock
