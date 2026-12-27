import PhaseTwo.GroundSequenceSchedule
import PhaseTwo.GroundSequenceJoin

/-! # A common strict filtration through every entry of a sequence of finite intervals -/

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


theorem sweep (hf : V.Intertwines W f) (len : ℕ → ℕ) (R : ℕ → ℕ → Submodule K M)
    (h₀ : R 0 0 = ⊥) (hl : ∀ n, R n (len n) = R (n+1) 0)
    (hs : ∀ n, V.CoeffStable (R n 0))
    (he : ∀ x ∈ T, ∃ n, x ∈ R n 0)
    (hfin : ∀ n k, Module.Finite K (R n k)) (hle : ∀ n k, R n k ≤ T)
    (step : ∀ n k, Step d V W f (R n k) (R n (k+1))) :
    ∃ J : Common d V W f T, ∀ n k, k ≤ len n → ∃ i, J.stage i = R n k := by
  obtain ⟨a,b,⟨ha,hb⟩,_,hstep,reach⟩ := schedule len
  let D (i : ℕ) := R (a i) (b i)
  have hd : D 0 = ⊥ := by rw [show D 0 = R (a 0) (b 0) from rfl,ha,hb,h₀]
  have hex (x : M) (hx : x ∈ T) : ∃ i, x ∈ D i := by
    obtain ⟨n,hn⟩ := he x hx
    obtain ⟨i,hi,hj⟩ := reach n 0 (Nat.zero_le _)
    exact ⟨i,by unfold D; rw [hi,hj]; exact hn⟩
  have hi (i) : Step d V W f (D i) (D (i+1)) := by
    unfold D
    rcases hstep i with ⟨h,k⟩|⟨h,k,u⟩
    · rw [h,k]; exact step _ _
    rw [h,k,u,hl]
    exact ⟨le_rfl,hs _,Or.inl rfl⟩
  obtain ⟨J,hJ⟩ := common_of_steps hf hd (fun _ => hle _ _) hex (fun _ => hfin _ _) hi
  refine ⟨J,fun n k hk => ?_⟩
  obtain ⟨i,hi,hj⟩ := reach n k hk
  obtain ⟨l,h⟩ := hJ i
  exact ⟨l,by rw [h]; unfold D; rw [hi,hj]⟩
end
end PhaseTwo.GroundSequence
