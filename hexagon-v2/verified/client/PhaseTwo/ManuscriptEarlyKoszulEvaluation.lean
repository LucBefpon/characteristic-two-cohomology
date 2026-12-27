import PhaseTwo.ManuscriptEarlyKoszulCompose

/-! # Evaluation of the free differential on a coordinate face -/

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

def near (a : D I) (s : Finset I) (b : D I) := ∀ i, i ∉ s → a i ≤ b i

omit [Fintype I] in
theorem near.mono {s : Finset I} (h : near a s b) (hle : b ≤ c) : near a s c :=
  fun i hi => (h i hi).trans (hle i)

omit [Fintype I] in
theorem near.step {s : Finset I} {i : I} (h : near a (insert i s) b)
    (hl : b ≤ a) (hn : ¬ near a s b) : b+atom i ≤ a := by
  have hi : b i < a i := by
    by_contra! hh
    apply hn
    intro j hj
    by_cases he : j = i
    · subst j;exact hh
    · exact h j (by simp [he,hj])
  rw [← le_sub_iff_add_le']
  exact by
    have ha : 0 < (a-b) i := sub_pos.mpr hi
    exact atom_le (sub_nonneg.mpr hl) ha

variable (ε : A →ₐ[K] K)

def Arrow.eval (f : Arrow R X Y) :=
  action (fun i j => ε (f.col i j)) K

omit [Fintype I] in
theorem Arrow.eval_act (x : X.idx → A) :
    f.eval ε (ε ∘ x) = ε ∘ f.act A x := by
  funext j
  simp only [Arrow.eval,action_apply,Function.comp_apply,Arrow.apply,smul_eq_mul,map_sum,map_mul]

omit [Fintype I] in
theorem Arrow.eval_near (f : Arrow R X Y) {x : X.idx → K} {s : Finset I}
    (h : ∀ j, near a s (X.deg j) → x j = 0) (i : Y.idx) (hi : near a s (Y.deg i)) :
    f.eval ε x i = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases he : f.col j i = 0
  · simp [he]
  · rw [h j (hi.mono (sub_nonneg.mp (R.pos (f.entry j i) he))),smul_zero]

omit [Fintype I] in
theorem Arrow.eval_agree (f : Arrow R X Y) {x y : X.idx → K} {s : Finset I}
    (h : ∀ j, near a s (X.deg j) → x j = y j) (i : Y.idx) (hi : near a s (Y.deg i)) :
    f.eval ε x i = f.eval ε y i := by
  have he := f.eval_near ε (x := x-y) (fun j hj => sub_eq_zero.mpr (h j hj)) i hi
  rwa [map_sub,Pi.sub_apply,sub_eq_zero] at he

omit [Fintype I] in
theorem Arrow.eval_cycle {x : X.idx → A} (hx : f.act A x = 0) :
    f.eval ε (ε ∘ x) = 0 := by rw [f.eval_act ε,hx];ext;simp

omit [Fintype I] in
theorem eval_correction {s : Finset I} {i : I} {p : Y.idx → X.idx → A}
    (hp : ∀ j, p j ∈ rows R.reg X (Y.deg j+atom i)) {x : Y.idx → A}
    (hx : ∀ j, near a (insert i s) (Y.deg j) → ε (x j) = 0)
    (l : X.idx) (hl : near a (insert i s) (X.deg l)) :
    ε (action p A x l) = 0 := by
  rw [action_apply,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases he : p j l = 0
  · rw [he,zero_smul,map_zero]
  have hh := hl.mono (sub_nonneg.mp (R.pos (rows_iff.mp (hp j) l) he))
  have h : near a (insert i s) (Y.deg j) := by
    intro k hk
    have hne : i ≠ k := by rintro rfl;exact hk (Finset.mem_insert_self _ _)
    simpa only [Pi.add_apply,atom,ite_eq_right hne,add_zero] using hh k hk
  rw [smul_eq_mul,map_mul,hx _ h,mul_zero]

end
end PhaseTwo.Manuscript.Koszul
