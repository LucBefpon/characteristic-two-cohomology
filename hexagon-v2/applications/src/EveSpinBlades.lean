import EveSpinCascade

/-! Matrix normalization of each negative root vector, with uniqueness
checked in the integral lattice. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}

def Blade (u : Fin n → CharTwo.Lattice m) (o : Bool) (a : CharTwo.Lattice m)
    (X : End n alt K) : Prop :=
  (alt = false ∧ ∃ i, a = u i ∧ X = wedge (slot K alt i (!o)) (rad K n alt)) ∨
  ∃ i j : Fin n, i < j ∧ ∃ b : Bool, a = u i + pm b (u j) ∧
    X = wedge (slot K alt i (!o)) (slot K alt j (if b then o else !o))

theorem Axes.sign_inj (h : Axes u) {i j : Fin n} {b c : Bool}
    (he : pm b (u i) = pm c (u j)) : i = j ∧ b = c := by
  obtain ⟨Y,hY⟩ := h i
  have q := congrArg (fun v => pair v Y) he
  simp only [pm_pair,hY] at q
  by_cases hij : j = i
  · subst j
    cases b <;> cases c <;> simp_all
  rw [ite_eq_right hij] at q
  split_ifs at q <;> omega

theorem Axes.short_long (h : Axes u) (i : Fin n) {j k : Fin n} (jk : j < k) (b : Bool) :
    u i ≠ u j + pm b (u k) := by
  intro he
  by_cases ij : i = j
  · subst i
    exact pm_ne (h.ne k) b (add_eq_left.mp he.symm)
  obtain ⟨Y,hY⟩ := h j
  have q := congrArg (fun v => pair v Y) he
  simp [add_pair,pm_pair,hY,ij,jk.ne'] at q

theorem Axes.long_inj (h : Axes u) {i j k l : Fin n} {b c : Bool}
    (ij : i < j) (kl : k < l) (he : u i + pm b (u j) = u k + pm c (u l)) :
    i = k ∧ j = l ∧ b = c := by
  have first {i j k l : Fin n} {b c : Bool} (ij : i < j) (kl : k < l)
      (he : u i + pm b (u j) = u k + pm c (u l)) : k ≤ i := by
    by_contra! hi
    obtain ⟨Y,hY⟩ := h i
    have q := congrArg (fun v => pair v Y) he
    simp [add_pair,pm_pair,hY,ij.ne',hi.ne',(hi.trans kl).ne'] at q
  have e := le_antisymm (first kl ij he.symm) (first ij kl he)
  subst k
  exact ⟨rfl,h.sign_inj (add_left_cancel he)⟩

omit [CharP K 2] in
theorem Blade.unique (h : Axes u) {a : CharTwo.Lattice m} {X Y : End n alt K}
    (hx : Blade u o a X) (hy : Blade u o a Y) : X = Y := by
  rcases hx with ⟨-,i,rfl,rfl⟩|⟨i,j,ij,b,rfl,rfl⟩ <;>
    rcases hy with ⟨-,k,he,rfl⟩|⟨k,l,kl,c,he,rfl⟩
  · obtain ⟨rfl,-⟩ := h.sign_inj (i := i) (j := k) (b := false) (c := false) he
    rfl
  · exact (h.short_long i kl c he).elim
  · exact (h.short_long k ij b he.symm).elim
  obtain ⟨rfl,rfl,rfl⟩ := h.long_inj ij kl he
  rfl

omit [CharP K 2] in
theorem Blade.image {p : ℕ} {v : Fin n → CharTwo.Lattice p}
    (e : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice p) {a : CharTwo.Lattice m} {X : End n alt K}
    (h : Blade (alongLevi e v) o a X) : Blade v o (e a) X := by
  rcases h with ⟨hf,i,rfl,he⟩|⟨i,j,ij,b,rfl,he⟩
  · exact .inl ⟨hf,i,e.apply_symm_apply _,he⟩
  exact .inr ⟨i,j,ij,b,by rw [map_add,map_pm,alongLevi,alongLevi,
    e.apply_symm_apply,e.apply_symm_apply],he⟩

omit [CharP K 2] in
theorem Blade.pull {p : ℕ} {v : Fin n → CharTwo.Lattice p}
    (e : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice p) {a : CharTwo.Lattice m} {X : End n alt K}
    (h : Blade v o (e a) X) : Blade (alongLevi e v) o a X := by
  rcases h with ⟨hf,i,eq,he⟩|⟨i,j,ij,b,eq,he⟩
  · exact .inl ⟨hf,i,(by rw [alongLevi,LinearEquiv.eq_symm_apply]; exact eq),he⟩
  exact .inr ⟨i,j,ij,b,by rw [alongLevi,alongLevi,← map_pm,← map_add,
    LinearEquiv.eq_symm_apply]; exact eq,he⟩

omit [CharP K 2] in
theorem blade_sum (h : Axes u) {l : List (Fin n)} (hl : l.Pairwise (· < ·))
    (he : alt = true → Even l.length) (f : CharTwo.Lattice m → End n alt K)
    (hf : ∀ a ∈ rootsOfBlocks u l, Blade u o a (f a)) :
    ∑ a ∈ rootsOfBlocks u l, f a = blocks K alt o l := by
  induction l using List.twoStepInduction with
  | nil => rw [rootsOfBlocks,Finset.sum_empty,blocks]
  | singleton i =>
    rw [rootsOfBlocks,Finset.sum_singleton,blocks]
    exact Blade.unique h (hf _ (by simp [rootsOfBlocks])) (.inl ⟨single_odd he,i,rfl,rfl⟩)
  | cons_cons i j l ih _ =>
    have hij := (List.pairwise_cons.mp hl).1 j (.head _)
    obtain ⟨h₁,h₂⟩ := rootsOfBlocks_step h hl
    rw [rootsOfBlocks,Finset.sum_insert h₁,Finset.sum_insert h₂,blocks,← add_assoc,
      H_slots j (!o),Bool.not_not,wedge_add]
    rw [rootsOfBlocks] at hf
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (ih
      (List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).2 (tail_even he)
        (fun a ha => hf _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))))
    · exact Blade.unique h (hf _ (Finset.mem_insert_self _ _)) (.inr ⟨i,j,hij,false,rfl,rfl⟩)
    exact Blade.unique h (hf _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      (.inr ⟨i,j,hij,true,sub_eq_add_neg _ _,rfl⟩)

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Slots.blade (h : Slots π T o u) (red : G.Reductive) (hp : CentralIsogeny π)
    (hn : 0 < n) (hd : alt = true → 2 ≤ n) {a : CharTwo.Lattice m} (ha : Pos alt u a) :
    ∃ x : G.lie, x ≠ 0 ∧ T.Weight (-a) x ∧ Blade u o a (project π x) := by
  rcases ha with ⟨hf,i,rfl⟩|⟨i,j,ij,b,rfl⟩
  · obtain ⟨x,hx,hw,hp'⟩ := h.short red hp hn hd hf i
    exact ⟨x,hx,hw,.inl ⟨hf,i,rfl,hp'⟩⟩
  obtain ⟨x,hx,hw,hp'⟩ := h.long red hp hn hd ij b
  exact ⟨x,hx,hw,.inr ⟨i,j,ij,b,rfl,hp'⟩⟩

#print axioms Blade.unique
#print axioms blade_sum
#print axioms Slots.blade
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
