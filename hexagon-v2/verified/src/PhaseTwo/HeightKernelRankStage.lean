import PhaseTwo.HeightKernelRank

/-! # Counting whole height stages and their successive layers -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
    {V : L.Representation M} {Z : L.Representation N}
    {P Q S T U : Submodule K M} {α μ : F.P} {m : ℤ} {x y : M}


theorem stage_multiplicity (m : ℤ) (μ : F.P) :
    multiplicity d V (S ⊓ d.W V m) μ =
      if d.height μ ≤ m then multiplicity d V S μ else 0 := by
  split
  · next h =>
      have he : topWeight d V (S ⊓ d.W V m) μ = topWeight d V S μ := by
        refine le_antisymm (topWeight_le inf_le_left) (fun x hx => ?_)
        exact ⟨⟨⟨hx.1.1,d.W_mono V h hx.1.2⟩,hx.1.2⟩,hx.2⟩
      rw [multiplicity,he]
      rfl
  next h =>
    have he : topWeight d V (S ⊓ d.W V m) μ = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => show x = 0 from ?_
      by_contra hn
      exact h ((d.split V).height_le ((d.split V).bound hx.1.1.2) hx.2 hn)
    rw [multiplicity,he]
    simp

/-- Dimension sum for heights at most m, with multiplicities c. -/
def cumulative (d : F.Data) (c : F.P → ℕ) (I : Finset F.P) (m : ℤ) : ℕ :=
  ∑ μ ∈ I, if d.height μ ≤ m then c μ * Module.finrank K (d.nabla μ) else 0

/-- Dimension sum for the single height m. -/
def row (d : F.Data) (c : F.P → ℕ) (I : Finset F.P) (m : ℤ) : ℕ :=
  ∑ μ ∈ I, if d.height μ = m then c μ * Module.finrank K (d.nabla μ) else 0

theorem cumulative_step (d : F.Data) (c : F.P → ℕ) (I : Finset F.P) (m : ℤ) :
    cumulative d c I (m - 1) + row d c I m = cumulative d c I m := by
  unfold cumulative row
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  split_ifs <;> omega

variable [CharP K 2] [Algebra.FiniteType K A]

theorem rank_filtered (red : L.Reductive) (J : GoodFiltrationSub d V S) {n : ℕ}
    (hn : J.stage n = S) :
    ∃ I : Finset F.P, (∀ μ, μ ∈ I ↔ 0 < multiplicity d V S μ) ∧
      ∀ m : ℤ, Module.finrank K (S ⊓ d.W V m : Submodule K M) =
        cumulative d (multiplicity d V S) I m := by
  have h := prefix_rank red J n
  rw [hn] at h
  obtain ⟨I,hi,_⟩ := h
  refine ⟨I,hi,fun m => ?_⟩
  let o := d.orderSectionData red
  have hf := prefix_rank red (cut o.big (o.parameters.contracts o.positive) J m) n
  change RankFormula d V (J.stage n ⊓ d.W V m) at hf
  rw [hn] at hf
  obtain ⟨T,ht,he⟩ := hf
  have hT : T ⊆ I := by
    intro μ hμ
    have hp := (ht μ).mp hμ
    rw [stage_multiplicity] at hp
    exact (hi μ).mpr (by split at hp <;> omega)
  rw [he I hT]
  simp only [stage_multiplicity,ite_mul,zero_mul,cumulative]


end
end PhaseTwo.HeightKernel
