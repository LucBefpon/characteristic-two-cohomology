import PhaseTwo.IsotypicGround
import PhaseTwo.GaloisBlockAddition

/-! # The scalar extension of each ground summand has exactly the prescribed rows -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
variable {E B N I : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup N] [Module E N]
    {J : AffineGroup E B} {W : J.Representation N}
variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {j : J.Isomorphism (H.extendField E)}
open HeightField
variable {R : Type} [CommRing R] [Algebra K R]
namespace Change
open GaloisAction
variable (p : Change j V W) (b : R ≃ₗ[K] M)
variable (d : Columns W I) [Finite I] [FiniteDimensional K E] [IsGalois K E]

omit [Finite I] in
theorem projection_support (s : GaloisBlock.System K E R I) (a : s.Index) (x : E ⊗[K] R) :
    (s.projection a).baseChange E x = x ↔ ∀ i, s.index i ≠ a → s.pr i x = 0 := by
  obtain ⟨j,rfl⟩ := s.index_onto a
  rw [s.projection_index,s.ground_base]
  constructor
  · intro he i hi
    rw [← he,s.pr_block_of_notMem (fun h => hi (s.index_iff.mpr h))]
  intro h
  apply s.separate
  intro i
  by_cases hi : i ∈ s.orbit j
  · rw [s.pr_block_of_mem hi]
  rw [s.pr_block_of_notMem hi,h i (fun e => hi (s.index_iff.mp e))]

omit [IsGalois K E] in
theorem proj_base (a : (p.system b d).Index) (x : E ⊗[K] R) :
    (p.proj b d a).baseChange E (LinearEquiv.baseChange K E R M b x) =
      LinearEquiv.baseChange K E R M b (((p.system b d).projection a).baseChange E x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    rw [LinearEquiv.baseChange_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
      LinearEquiv.baseChange_tmul,proj,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]

theorem mem_space (a : (p.system b d).Index) (x : E ⊗[K] M) :
    x ∈ (p.space b d a).baseChange E ↔ (p.proj b d a).baseChange E x = x := by
  rw [space,GaloisProjection.range_base]
  constructor
  · rintro ⟨x,rfl⟩
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,p.proj_idem]
  exact fun he => ⟨x,he⟩

theorem space_support (a : (p.system b d).Index) (x : E ⊗[K] M) :
    x ∈ (p.space b d a).baseChange E ↔
      ∀ i, (p.system b d).index i ≠ a → d.p i (p.e x) = 0 := by
  obtain ⟨x,rfl⟩ := (LinearEquiv.baseChange K E R M b).surjective x
  rw [p.mem_space,p.proj_base,(LinearEquiv.baseChange K E R M b).injective.eq_iff,projection_support]
  exact forall_congr' fun i => forall_congr' fun _ => p.system_zero b d i x

omit [Finite I] [FiniteDimensional K E] [IsGalois K E] in
theorem base_permute (σ : E ≃ₐ[K] E) (x : E ⊗[K] R) :
    σ.toLinearMap.rTensor M (LinearEquiv.baseChange K E R M b x) =
      LinearEquiv.baseChange K E R M b (permute σ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    rw [LinearEquiv.baseChange_tmul,LinearMap.rTensor_tmul,permute_tmul,LinearEquiv.baseChange_tmul]
    rfl

omit [FiniteDimensional K E] [IsGalois K E] in
theorem move_zero (σ : E ≃ₐ[K] E) (i : I) (x : E ⊗[K] M) :
    d.p ((p.system b d).move σ i) (p.e (σ.toLinearMap.rTensor M x)) = 0 ↔ d.p i (p.e x) = 0 := by
  obtain ⟨x,rfl⟩ := (LinearEquiv.baseChange K E R M b).surjective x
  rw [base_permute]
  change d.p _ (p.model b (permute σ x)) = 0 ↔ d.p _ (p.model b x) = 0
  rw [← p.system_zero,← p.system_zero,(p.system b d).move_pr]
  exact ⟨fun h => by rw [← symm_permute σ ((p.system b d).pr i x),h,map_zero],
    fun h => by rw [h,map_zero]⟩

end Change
end
end PhaseTwo.Isotypic
