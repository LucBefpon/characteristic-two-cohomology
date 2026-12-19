import CharTwo.Lattice

/-!
# Integral cocharacters separating a finite set of weights

A line through a previously chosen cocharacter avoids all the new
hyperplanes after excluding finitely many integral parameters.
-/

namespace CharTwo.Lattice
set_option autoImplicit false

variable {r : ℕ}

theorem local_pair_scale (a b : Lattice r) (n : ℤ) :
    pair a (n • b) = n * pair a b := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem local_pair_diff (a b c : Lattice r) :
    pair (a-b) c = pair a c - pair b c := by
  simp only [pair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem local_pair_single (a : Lattice r) (i : Fin r) :
    pair a (Pi.single i 1) = a i := by
  simp [pair, Pi.single_apply]

theorem avoid (S : Finset (Lattice r)) (h : ∀ a ∈ S, a ≠ 0) :
    ∃ v, ∀ a ∈ S, pair a v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨v,hv⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    by_cases he : pair a v ≠ 0
    · exact ⟨v,fun b hb => (Finset.mem_insert.mp hb).elim (fun e => e.symm ▸ he) (hv b)⟩
    push Not at he
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hz
      exact h a (Finset.mem_insert_self _ _) (funext hz)
    let w : Lattice r := Pi.single i 1
    obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (S.image (fun b => -pair b w / pair b v))
    refine ⟨w + n • v, fun b hb => ?_⟩
    rw [pair_add, local_pair_scale]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [he, mul_zero, add_zero, show pair b w = b i from local_pair_single b i]
      exact hi
    · intro hz
      apply hn
      refine Finset.mem_image.mpr ⟨b,hb,?_⟩
      rw [show -pair b w = n * pair b v by omega, Int.mul_ediv_cancel _ (hv _ hb)]

theorem separates (S : Finset (Lattice r)) :
    ∃ v, Set.InjOn (fun a => pair a v) (S : Set (Lattice r)) := by
  classical
  let D := ((S ×ˢ S).image (fun p => p.1 - p.2)).erase 0
  obtain ⟨v,hv⟩ := avoid D (fun _ h => (Finset.mem_erase.mp h).1)
  refine ⟨v,fun a ha b hb he => ?_⟩
  by_contra hn
  have hd : a - b ∈ D := Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hn,
    Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
  exact hv _ hd ((local_pair_diff _ _ _).trans (sub_eq_zero.mpr he))

theorem exposes (S : Finset (Lattice r)) (h : ∃ a ∈ S, a ≠ 0) :
    ∃ (v a : Lattice r), a ∈ S ∧ 0 < pair a v ∧ ∀ b ∈ S, b ≠ a → pair b v < pair a v := by
  classical
  obtain ⟨b,hb,hb0⟩ := h
  obtain ⟨w,hw⟩ := separates (insert 0 S)
  have hin : Set.InjOn (fun a => pair a w) (S : Set (Lattice r)) :=
    hw.mono (fun _ hx => Finset.mem_insert_of_mem hx)
  have hn : pair b w ≠ 0 := fun he => hb0 (hw (Finset.mem_insert_of_mem hb)
    (Finset.mem_insert_self _ _) (he.trans (zero_pair w).symm))
  obtain ⟨v,hp,hv⟩ : ∃ v, 0 < pair b v ∧ Set.InjOn (fun a => pair a v) (S : Set (Lattice r)) := by
    rcases lt_or_gt_of_ne hn with h | h
    · refine ⟨(-1 : ℤ) • w, ?_, fun a ha c hc he => hin ha hc ?_⟩
      · rw [local_pair_scale,neg_one_mul]
        omega
      · dsimp only at he ⊢
        rwa [local_pair_scale,local_pair_scale,neg_one_mul,neg_one_mul,neg_inj] at he
    · exact ⟨w,h,hin⟩
  obtain ⟨a,ha,hm⟩ := S.exists_max_image (fun i => pair i v) ⟨_,hb⟩
  exact ⟨v,a,ha,hp.trans_le (hm _ hb),fun c hc hn =>
    lt_of_le_of_ne (hm _ hc) fun he => hn (hv hc ha he)⟩

end CharTwo.Lattice
