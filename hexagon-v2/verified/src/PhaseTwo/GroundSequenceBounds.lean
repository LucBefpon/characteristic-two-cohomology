import PhaseTwo.GroundFiltrationGraded

/-! # Separation of a degree from the earlier degrees in both source and image -/

namespace PhaseTwo.GroundSequence
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundFiltration HeightKernel GroundSection
variable {P Q T S : Submodule K M} {μ : F.P} {D : Type} [AddCommGroup D] [Module K D]
    {W : G.frobeniusTwist.Representation D} {f : M →ₗ[K] D} {P' Q' : Submodule K D}
variable {E : ℕ → Submodule K M} {E' : ℕ → Submodule K D} {T' : Submodule K D}


omit [CharP K 2] in
theorem cutoff_separate (e : SumData T E) (n : ℕ) : cutoff E n ⊓ E n ≤ ⊥ := by
  have hz : cutoff E n ≤ LinearMap.ker (e.π n) :=
    Finset.sup_le fun q hq => e.lower n q (Finset.mem_range.mp hq)
  intro x hx
  exact (Submodule.mem_bot K).mpr ((e.fixes n x hx.2).symm.trans (LinearMap.mem_ker.mp (hz hx.1)))

omit [CharP K 2] in
theorem cutoff_image (h : ∀ n, (E n).map f ≤ E' n) (n : ℕ) :
    (cutoff E n).map f ≤ cutoff E' n := by
  induction n with
  | zero => rw [cutoff_zero,cutoff_zero,Submodule.map_bot]
  | succ n ih => rw [cutoff_succ,cutoff_succ,Submodule.map_sup]; exact sup_le_sup ih (h n)

omit [CharP K 2] in
theorem cutoff_exhaustive (e : SumData T E) (x : M) (hx : x ∈ T) : ∃ n, x ∈ cutoff E n := by
  obtain ⟨s,he⟩ := e.full x hx
  refine ⟨s.sup id + 1,?_⟩
  rw [← he]
  refine Submodule.sum_mem _ (fun i hi => ?_)
  have hv : i < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  exact (Finset.le_sup (f := E) (Finset.mem_range.mpr hv)) (e.projects i x hx)

theorem cutoff_stable (h : ∀ n, V.CoeffStable (E n)) (n : ℕ) :
    V.CoeffStable (cutoff E n) := by
  induction n with
  | zero => rw [cutoff_zero]; exact stable_bot V
  | succ n ih => rw [cutoff_succ]; exact stable_sup ih (h n)
end
end PhaseTwo.GroundSequence
