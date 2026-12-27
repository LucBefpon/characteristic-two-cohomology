import PhaseTwo.GroundSequenceCommon

/-! # Joining finite aligned chains while retaining marked stages -/

namespace PhaseTwo.GroundSequence
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [Infinite L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundFiltration HeightKernel GroundSection
variable {P Q T S : Submodule K M} {μ : F.P} {D : Type} [AddCommGroup D] [Module K D]
    {W : G.frobeniusTwist.Representation D} {f : M →ₗ[K] D} {P' Q' : Submodule K D}


theorem common_of_steps (hf : V.Intertwines W f)
    {b : ℕ → Submodule K M} (h₀ : b 0 = ⊥)
    (hl : ∀ n, b n ≤ T) (he : ∀ x ∈ T, ∃ n, x ∈ b n)
    (hfin : ∀ n, Module.Finite K (b n)) (hs : ∀ n, Step d V W f (b n) (b (n+1))) :
    ∃ J : Common d V W f T, ∀ n, ∃ i, J.stage i = b n := by
  have hm := monotone_nat_of_le_succ (fun n => (hs n).1)
  obtain ⟨j,hj,hmono,hstrict,hstep,hr⟩ := LeviCheck.reindex b hm hl he hfin hs
  refine ⟨⟨⟨b ∘ j,by simp only [Function.comp_apply,hj,h₀],hm.comp hmono.monotone,
    fun _ => hl _,?_,hstrict,?_,fun n => (hstep n).source.2.2⟩,hf,hstep⟩,hr⟩
  · intro x hx
    obtain ⟨n,hn⟩ := he x hx
    obtain ⟨i,hi⟩ := hr n
    exact ⟨i,hi.ge hn⟩
  intro n
  cases n with
  | zero => rw [Function.comp_apply,hj,h₀]; exact stable_bot V
  | succ n => exact (hstep n).2.1

theorem Steps.bounded (h : Steps d V W f P Q) (hle : Q ≤ T) (hf : Module.Finite K Q) :
    CharTwo.Chain (fun X Y => Step d V W f X Y ∧ Y ≤ T ∧ Module.Finite K Y) P Q := by
  refine ABDegree.series_induction (C := fun R => R ≤ T → Module.Finite K R →
    CharTwo.Chain (fun X Y => Step d V W f X Y ∧ Y ≤ T ∧ Module.Finite K Y) P R) h
    (fun _ _ => CharTwo.Chain.refl _) ?_ hle hf
  intro X Y _ ih hs hy hfin
  have hx := Module.Finite.of_injective (Submodule.inclusion hs.1) (Submodule.inclusion_injective _)
  exact (ih (le_trans hs.1 hy) hx).snoc ⟨hs,hy,hfin⟩

theorem join (hf : V.Intertwines W f) {R : ℕ → Submodule K M}
    (h₀ : R 0 = ⊥) (hs : ∀ n, V.CoeffStable (R n))
    (hfin : ∀ n, Module.Finite K (R n)) (hl : ∀ n, R n ≤ T)
    (he : ∀ x ∈ T, ∃ n, x ∈ R n) (hc : ∀ n, Steps d V W f (R n) (R (n+1))) :
    ∃ J : Common d V W f T, ∀ n, ∃ i, J.stage i = R n := by
  obtain ⟨b,hz,ha,hb⟩ := CharTwo.Chain.join R
    (fun n => (hc n).bounded (hl _) (hfin _))
    (fun n => ⟨⟨le_rfl,hs _,Or.inl rfl⟩,hl _,hfin _⟩)
  have hle (n : ℕ) : b n ≤ T := by
    cases n with
    | zero => exact hz ▸ hl 0
    | succ n => exact (ha n).2.1
  have hfi (n : ℕ) : Module.Finite K (b n) := by
    cases n with
    | zero => exact hz ▸ hfin 0
    | succ n => exact (ha n).2.2
  have hex (x : M) (hx : x ∈ T) : ∃ n, x ∈ b n := by
    obtain ⟨n,hn⟩ := he x hx
    obtain ⟨i,hi⟩ := hb n
    exact ⟨i,hi.ge hn⟩
  obtain ⟨J,hJ⟩ := common_of_steps hf (hz.trans h₀) hle hex hfi (fun n => (ha n).1)
  refine ⟨J,fun n => ?_⟩
  obtain ⟨i,hi⟩ := hb n
  obtain ⟨l,hl⟩ := hJ i
  exact ⟨l,hl.trans hi⟩
end
end PhaseTwo.GroundSequence
