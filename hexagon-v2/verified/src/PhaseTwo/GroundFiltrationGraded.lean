import PhaseTwo.GroundFiltrationAppend
import PhaseTwo.GroundFiltrationRefined

/-! # Joining the finite geometric-degree filtrations over K -/

namespace PhaseTwo.GroundFiltration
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
open GroundSection HeightKernel
variable {P Q T : Submodule K M} {μ : F.P}


/-- Homogeneous direct sum data on an actual subspace of the ambient module. -/
structure SumData (T : Submodule K M) (D : ℕ → Submodule K M) where
  π : ℕ → M →ₗ[K] M
  le : ∀ n, D n ≤ T
  projects : ∀ n x, x ∈ T → π n x ∈ D n
  fixes : ∀ n x, x ∈ D n → π n x = x
  lower : ∀ n q, q < n → D q ≤ LinearMap.ker (π n)
  full : ∀ x ∈ T, ∃ s : Finset ℕ, ∑ i ∈ s, π i x = x

/-- All degrees strictly below n. -/
def cutoff (D : ℕ → Submodule K M) (n : ℕ) := (Finset.range n).sup D

omit [CharP K 2] in
theorem cutoff_zero (D : ℕ → Submodule K M) : cutoff D 0 = ⊥ := by simp [cutoff]

omit [CharP K 2] in
theorem cutoff_succ (D : ℕ → Submodule K M) (n : ℕ) :
    cutoff D (n+1) = cutoff D n ⊔ D n := by
  rw [cutoff,cutoff,Finset.range_add_one,Finset.sup_insert,sup_comm]

def Through (d : F.Data) (V : G.frobeniusTwist.Representation M)
    (T : Submodule K M) (D : ℕ → Submodule K M) : Prop :=
  ∃ J : Filtration d V T, ∀ n, ∃ i, J.stage i = cutoff D n

variable {D : ℕ → Submodule K M}

theorem Through.good (h : Through d V T D) : Good d V T := h.elim fun J _ => ⟨J⟩

theorem SumData.join (e : SumData T D)
    (hs : ∀ n, V.CoeffStable (D n)) (hf : ∀ n, Module.Finite K (D n))
    (hsr : ∀ n, Series d V ⊥ (D n)) : Through d V T D := by
  have ha (n : ℕ) : V.CoeffStable (cutoff D n) := by
    induction n with
    | zero => rw [cutoff_zero]; exact stable_bot V
    | succ n ih => rw [cutoff_succ]; exact stable_sup ih (hs n)
  have hb (n : ℕ) : Module.Finite K (cutoff D n) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_finset_sup _ _ fun j _ =>
      Module.Finite.iff_fg.mp (hf j))
  have hl (n : ℕ) : cutoff D n ≤ T := Finset.sup_le (fun i _ => e.le i)
  have hex (x : M) (hx : x ∈ T) : ∃ n, x ∈ cutoff D n := by
    obtain ⟨s,he⟩ := e.full x hx
    refine ⟨s.sup id + 1,?_⟩
    rw [← he]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    have hv : i < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    exact (Finset.le_sup (f := D) (Finset.mem_range.mpr hv)) (e.projects i x hx)
  refine GroundFiltration.join (cutoff_zero D) ha hb hl hex ?_
  intro n
  have hk : cutoff D n ≤ LinearMap.ker (e.π n) :=
    Finset.sup_le fun i hi => e.lower n i (Finset.mem_range.mp hi)
  rw [cutoff_succ]
  simpa only [sup_bot_eq] using (hsr n).append (e.π n) (ha n) hk (e.fixes n)

theorem collect {R : ℕ → ℤ → Submodule K M} {c : ℕ → F.P → ℕ}
    (e : SumData T D) (h : ∀ q, Refined d V (D q) (R q) (c q)) :
    Through d V T D :=
  e.join (fun q => (h q).stable) (fun q => (h q).finite) (fun q => (h q).series)

end
end PhaseTwo.GroundFiltration
