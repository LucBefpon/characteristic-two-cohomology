import PhaseTwo.ManuscriptEarlyKoszulCompose

/-! # Trivial cycles are sums of free cycles times single coefficients -/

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

/-- The homotopy in the last degree does not require a further term
of the resolution. Its defect is a family of free cycles. -/
theorem Stage.defect (hf : Stage R n f) {u : A} (hu : u ∈ R a) (ha : 0 < size a) :
    ∃ l : X.idx → X.idx → A, (∀ i, l i ∈ cycles f R.reg (X.deg i + a)) ∧
      ∀ x : X.idx → A, f.act A x = 0 → action l A x = u • x := by
  obtain ⟨p,hp,h⟩ := hf.splits hu ha
  let l (i : X.idx) := u • Pi.single i (1:A) - action p A (f.col i)
  refine ⟨l,fun i => cycles_iff.mpr ⟨?_,?_⟩,?_⟩
  · have he : Pi.single i 1 ∈ rows R.reg X (X.deg i) :=
      rows_single _ i (by rw [sub_self];exact R.unit)
    refine Submodule.sub_mem _ ?_ (action_rows hp (f.mem i))
    rw [add_comm]
    exact rows_smul hu he
  · unfold l
    rw [map_sub,map_smul,f.basis,h i,sub_self]
  · intro x hx
    have hm (i : X.idx) : action (Arrow.id R X).col A (l i) =
        u • Pi.single i 1 - action p A (f.col i) := Arrow.id_act R X (l i)
    have he := action_homotopy (Arrow.id R X).col u p l hm x
    rw [hx,map_zero,sub_zero] at he
    exact (Arrow.id_act R X _).symm.trans he

variable {M : Parts R A}

theorem Stage.trivial_induction (hf : Stage R n f) {P : (X.idx → A) → Prop}
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hc : ∀ b, size b < size a → ∀ v ∈ M b, ∀ y ∈ cycles f R.reg (a-b), P (v • y))
    {x} (hx : x ∈ trivialCycles f M a) : P x := by
  suffices ∀ c : K, P (c • x) by simpa using this 1
  induction hx using Submodule.span_induction with
  | zero => intro c;rw [smul_zero];exact hz
  | add x y _ _ hx hy => intro c;rw [smul_add];exact ha _ _ (hx c) (hy c)
  | smul c x _ hx => intro e;rw [smul_smul];exact hx _
  | mem x hx =>
    intro c
    change Basic f M a x at hx
    cases hx with
    | @coeff b v y hb hv hy =>
      have h : (fun i => y i • v) = v • y := by funext i;exact mul_comm _ _
      rw [h,← smul_assoc]
      exact hc b hb _ (Submodule.smul_mem _ _ hv) y hy
    | @low b u y hb hu hy =>
      obtain ⟨l,hl,he⟩ := hf.defect hu (by rw [map_sub];omega)
      rw [← he _ (cycles_iff.mp hy).2]
      have h : c • action l A y = ∑ i, (c • y i) • l i := by
        funext j
        rw [Pi.smul_apply,action_apply,Finset.smul_sum,Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Pi.smul_apply,smul_assoc,smul_eq_mul,smul_eq_mul,mul_comm]
      rw [h]
      apply Finset.sum_induction _ _ ha hz
      intro i _
      refine hc (b-X.deg i) (by rw [map_sub,hf.pure i];omega)
        _ (Submodule.smul_mem _ _ (rows_iff.mp (cycles_iff.mp hy).1 i)) _ ?_
      rw [show a-(b-X.deg i) = X.deg i + (a-b) by abel]
      exact hl i

end
end PhaseTwo.Manuscript.Koszul
