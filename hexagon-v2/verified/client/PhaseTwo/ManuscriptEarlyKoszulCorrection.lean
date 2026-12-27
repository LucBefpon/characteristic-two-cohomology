import PhaseTwo.ManuscriptEarlyKoszulEvaluation

/-! # The last homotopy and its pointwise correction -/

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

omit [Fintype I] in
theorem Splits.residual {p : Y.idx → X.idx → A} {u : A} (hu : u ∈ R b)
    (hp : Splits f u b p) {r : X.idx → A} (hr : r ∈ rows R.reg X (a-b)) :
    u • r - action p A (f.act A r) ∈ cycles f R.reg a := by
  apply cycles_iff.mpr
  constructor
  · refine Submodule.sub_mem _ ?_ ?_
    · simpa only [add_sub_cancel] using rows_smul hu hr
    · simpa only [sub_add_cancel] using action_rows hp.1 (f.graded hr)
  rw [map_sub,map_smul,sub_eq_zero]
  change u • action f.col A r =
    action f.col A (action p A (action f.col A r))
  rw [action_comp p,action_comp]
  funext j
  rw [Pi.smul_apply,action_apply,action_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change _ = f.act A (action p A (f.col i)) j • r i
    rw [hp.2,Pi.smul_apply,smul_assoc]

def Evaluates (R : RingParts K A I) (ε : A →ₐ[K] K) : Prop :=
  ∀ a, 0 ≤ a → ∀ c, ∃ u ∈ R a, ε u = c

omit [Fintype I] in
theorem Evaluates.partial (h : Evaluates R ε) {x : X.idx → K}
    (hx : ∀ j, x j ≠ 0 → X.deg j ≤ a) {s : Finset I}
    (hs : ∀ j, near a s (X.deg j) → x j = 0) (i : I) :
    ∃ r ∈ rows R.reg X (a-atom i),
      ∀ j, near a (insert i s) (X.deg j) → ε (r j) = x j := by
  have H (j : X.idx) : ∃ u ∈ R ((a-atom i)-X.deg j),
      near a (insert i s) (X.deg j) → ε u = x j := by
    by_cases hm : near a (insert i s) (X.deg j)
    · by_cases hz : x j = 0
      · exact ⟨0,Submodule.zero_mem _,fun _ => (map_zero ε).trans hz.symm⟩
      have hh := hm.step (hx j hz) (fun he => hz (hs j he))
      obtain ⟨u,hu,he⟩ := h _ (sub_nonneg.mpr (le_sub_iff_add_le.mpr hh)) (x j)
      exact ⟨u,hu,fun _ => he⟩
    · exact ⟨0,Submodule.zero_mem _,fun he => (hm he).elim⟩
  choose r hr he using H
  exact ⟨r,rows_iff.mpr hr,he⟩

theorem Evaluates.correct (h : Evaluates R ε) (hf : Stage R n f) {x : X.idx → K}
    (hx : ∀ j, x j ≠ 0 → X.deg j ≤ a) (hc : f.eval ε x = 0) {s : Finset I}
    (hs : ∀ j, near a s (X.deg j) → x j = 0) (i : I) :
    ∃ y ∈ cycles f R.reg a,
      ∀ j, near a (insert i s) (X.deg j) → ε (y j) = x j := by
  obtain ⟨r,hr,he⟩ := h.partial hx hs i
  obtain ⟨u,hu,he'⟩ := h _ (atom_nonneg i) 1
  obtain ⟨p,hp⟩ := hf.splits hu (by rw [size_atom];decide)
  refine ⟨_,Splits.residual hu hp hr,?_⟩
  intro l hl
  have h₀ (j) (hj : near a (insert i s) (Y.deg j)) : ε (f.act A r j) = 0 := by
    have hh := f.eval_agree ε (x := ε ∘ r) (y := x) he j hj
    rw [hc,f.eval_act] at hh
    exact hh
  rw [Pi.sub_apply,map_sub,eval_correction ε hp.1 h₀ l hl,sub_zero,
    Pi.smul_apply,smul_eq_mul,map_mul,he',one_mul,he l hl]

end
end PhaseTwo.Manuscript.Koszul
