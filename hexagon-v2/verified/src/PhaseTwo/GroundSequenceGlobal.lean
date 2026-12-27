import PhaseTwo.GroundSequenceBounds
import PhaseTwo.GroundSequenceSweep
import PhaseTwo.GroundSequenceAppend
import PhaseTwo.GroundSequenceHeight

/-! # A simultaneous good filtration through all degree and height cuts -/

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


/-- The global sequence passes through every degree cutoff and every
Levi height cutoff within the current degree. -/
def Full (d : F.Data) (V : G.frobeniusTwist.Representation M)
    (W : G.frobeniusTwist.Representation D) (f : M →ₗ[K] D) (T : Submodule K M)
    (E : ℕ → Submodule K M) (R : ℕ → ℤ → Submodule K M) : Prop :=
  ∃ J : Common d V W f T, (∀ n, ∃ i, J.stage i = cutoff E n) ∧
    ∀ n m, ∃ i, J.stage i = cutoff E n ⊔ R n m

theorem merge (e : SumData T E) (e' : SumData T' E')
    (ho : ∀ n, (E n).map f ≤ E' n) {R : ℕ → ℤ → Submodule K M}
    (h : ∀ n, Joint d V W f (E n) (R n)) : Full d V W f T E R := by
  choose J hJ using fun n => (h n).2
  let _ (n : ℕ) : Module.Finite K (E n) := (h n).1
  choose len hlen using fun n => (J n).toFiltration.finished
  let B (n k : ℕ) := cutoff E n ⊔ (J n).stage k
  have h₀ (n) : B n 0 = cutoff E n := by rw [show B n 0 = _ ⊔ _ from rfl,(J n).zero,sup_bot_eq]
  have hl (n) : B n (len n) = B (n+1) 0 := by
    rw [h₀,cutoff_succ]; unfold B; rw [hlen]
  have hs (n) : V.CoeffStable (cutoff E n) := by
    refine cutoff_stable (fun i => ?_) n
    rw [← hlen i]
    exact (J i).stable _
  have he (x : M) (hx : x ∈ T) : ∃ n, x ∈ B n 0 := by
    obtain ⟨n,hn⟩ := cutoff_exhaustive e x hx
    exact ⟨n,(h₀ n).ge hn⟩
  have hfin (n k : ℕ) : Module.Finite K (B n k) :=
    Module.Finite.iff_fg.mpr ((Submodule.fg_finset_sup (Finset.range n) E
      (fun j _ => Module.Finite.iff_fg.mp (h j).1)).sup
      (Module.Finite.iff_fg.mp ((J n).strict k).1))
  have hle (n k : ℕ) : B n k ≤ T :=
    sup_le (Finset.sup_le (fun i _ => e.le i)) (le_trans ((J n).le k) (e.le n))
  have step (n k : ℕ) : Step d V W f (B n k) (B n (k+1)) := by
    refine ((J n).aligned k).append (J n).natural (hs n) ?_ ?_
    · exact le_trans (inf_le_inf_left _ ((J n).le _)) (cutoff_separate e n)
    exact le_trans (inf_le_inf (cutoff_image ho n)
      (le_trans (Submodule.map_mono ((J n).le _)) (ho n))) (cutoff_separate e' n)
  obtain ⟨I,hI⟩ := sweep (J 0).natural len B ((h₀ 0).trans (cutoff_zero E)) hl
    (fun n => by rw [h₀]; exact hs n) he hfin hle step
  refine ⟨I,fun n => ?_,fun n m => ?_⟩
  · obtain ⟨i,hi⟩ := hI n 0 (Nat.zero_le _)
    exact ⟨i,hi.trans (h₀ n)⟩
  obtain ⟨k,hk⟩ := hJ n m
  have hb : (J n).stage (min k (len n)) = R n m := by
    rcases le_total k (len n) with hl|hl
    · rwa [min_eq_left hl]
    rw [min_eq_right hl,← hk]
    exact le_antisymm ((J n).mono hl) (le_trans ((J n).le k) (hlen n).ge)
  obtain ⟨i,hi⟩ := hI n _ (min_le_right k (len n))
  exact ⟨i,hi.trans (congrArg (cutoff E n ⊔ ·) hb)⟩
end
end PhaseTwo.GroundSequence
