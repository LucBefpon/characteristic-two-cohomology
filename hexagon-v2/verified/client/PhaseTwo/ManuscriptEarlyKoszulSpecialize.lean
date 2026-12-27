import PhaseTwo.ManuscriptEarlyKoszulCorrection

/-! # Specializing the kernel to a torus-valued point -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}

variable {U V W : Slots I} {S T : RingParts K A I}
variable {J : Type} [Fintype J]

variable {ε : A →ₐ[K] K}

theorem Evaluates.lift_near (h : Evaluates R ε) (hf : Stage R n f) (ha : (n:ℤ) < size a)
    {x : X.idx → K} (hx : ∀ j, x j ≠ 0 → X.deg j ≤ a) (hc : f.eval ε x = 0)
    (s : Finset I) :
    ∃ y ∈ cycles f R.reg a, ∀ j, near a s (X.deg j) → ε (y j) = x j := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,Submodule.zero_mem _,?_⟩
    intro j hj
    have h : a ≤ X.deg j := fun i => hj i (Finset.notMem_empty _)
    exact ((ha.trans_le (size_mono h)).ne (hf.pure j).symm).elim
  | @insert i s _ ih =>
    obtain ⟨y,hy,he⟩ := ih
    let z := x - ε ∘ y
    have hz (j) (hj : z j ≠ 0) : X.deg j ≤ a := by
      by_contra h
      have hx' := not_not.mp (mt (hx j) h)
      have hy' := Parts.of_neg (rows_iff.mp (cycles_iff.mp hy).1 j)
        (mt sub_nonneg.mp h)
      exact hj (by simp [z,hx',hy'])
    have hc' : f.eval ε z = 0 := by
      rw [show z = x-ε ∘ y from rfl,map_sub,hc,f.eval_cycle ε (cycles_iff.mp hy).2,sub_zero]
    have hs (j) (hj : near a s (X.deg j)) : z j = 0 := sub_eq_zero.mpr (he j hj).symm
    obtain ⟨w,hw,hw'⟩ := h.correct hf hz hc' hs i
    refine ⟨w+y,Submodule.add_mem _ hw hy,?_⟩
    intro j hj
    rw [Pi.add_apply,map_add,hw' j hj]
    exact sub_add_cancel _ _

theorem Evaluates.lift (h : Evaluates R ε) (hf : Stage R n f) (ha : (n:ℤ) < size a)
    {x : X.idx → K} (hx : ∀ j, x j ≠ 0 → X.deg j ≤ a) (hc : f.eval ε x = 0) :
    ∃ y ∈ cycles f R.reg a, ε ∘ y = x := by
  obtain ⟨y,hy,he⟩ := h.lift_near hf ha hx hc Finset.univ
  exact ⟨y,hy,funext fun j => he j (fun k hk => (hk (Finset.mem_univ _)).elim)⟩

end
end PhaseTwo.Manuscript.Koszul
