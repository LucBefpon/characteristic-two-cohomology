import EveSpinMoving

/-! One round of the printed recursion. Use the coroot of the sum, then the
coroot of the difference, as the respective tests for highest roots. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo.Lattice
variable {n m : ℕ} {alt : Bool} {i j : Fin n} {l : List (Fin n)}
  {u : Fin n → CharTwo.Lattice m} {a Y : CharTwo.Lattice m}
  {S : Finset (CharTwo.Lattice m)} {y : CharTwo.Lattice m → CharTwo.Lattice m}

theorem OnList.nil (a : CharTwo.Lattice m) : ¬ OnList alt u [] a := by simp [OnList]

theorem OnList.one (i : Fin n) (a : CharTwo.Lattice m) :
    OnList alt u [i] a ↔ alt = false ∧ a = u i := by simp [OnList]

theorem OnList.cons (hi : ∀ k ∈ l, i < k) (a : CharTwo.Lattice m) :
    OnList alt u (i::l) a ↔ (alt = false ∧ a = u i) ∨
      (∃ k ∈ l, ∃ b, a = u i + pm b (u k)) ∨ OnList alt u l a := by
  constructor
  · rintro (⟨hf,k,hk,rfl⟩|⟨k,hk,s,hs,hks,b,rfl⟩)
    · rcases List.mem_cons.mp hk with rfl|hk
      · exact .inl ⟨hf,rfl⟩
      exact .inr (.inr (.inl ⟨hf,k,hk,rfl⟩))
    rcases List.mem_cons.mp hs with es|hs'
    · subst s
      rcases List.mem_cons.mp hk with ek|hk
      · exact (hks.ne ek).elim
      exact (hks.asymm (hi k hk)).elim
    rcases List.mem_cons.mp hk with rfl|hk
    · exact .inr (.inl ⟨s,hs',b,rfl⟩)
    exact .inr (.inr (.inr ⟨k,hk,s,hs',hks,b,rfl⟩))
  rintro (⟨hf,rfl⟩|⟨k,hk,b,rfl⟩|⟨hf,k,hk,rfl⟩|⟨k,hk,s,hs,hks,b,rfl⟩)
  · exact .inl ⟨hf,i,.head _,rfl⟩
  · exact .inr ⟨i,.head _,k,.tail _ hk,hi k hk,b,rfl⟩
  · exact .inl ⟨hf,k,.tail _ hk,rfl⟩
  exact .inr ⟨k,.tail _ hk,s,.tail _ hs,hks,b,rfl⟩

theorem OnList.zero_pair (h : OnList alt u l a)
    (hz : ∀ k ∈ l, pair (u k) Y = 0) : pair a Y = 0 := by
  rcases h with ⟨-,k,hk,rfl⟩|⟨k,hk,s,hs,_,b,rfl⟩
  · exact hz k hk
  simp [add_pair,pm_pair,hz k hk,hz s hs]

theorem highest_by (ha : a ∈ S) (Y : CharTwo.Lattice m)
    (h : ∀ b ∈ S, 0 ≤ pair b Y ∧ (pair a Y ≤ pair b Y → b = a)) :
    Highest S a := by
  refine ⟨ha,fun b hb hc => (h b hb).2 ?_⟩
  have hn (c) (hc : c ∈ AddSubmonoid.closure (S : Set (CharTwo.Lattice m))) :
      0 ≤ pair c Y := by
    induction hc using AddSubmonoid.closure_induction with
    | mem c hc => exact (h _ hc).1
    | zero => rw [zero_pair]
    | add b c _ _ h₁ h₂ => rw [add_pair]; exact add_nonneg h₁ h₂
  have he := hn _ hc
  rwa [sub_pair,sub_nonneg] at he

def Evaluates (u : Fin n → CharTwo.Lattice m) (i j : Fin n) (b : Bool)
    (Y : CharTwo.Lattice m) : Prop :=
  ∀ k, pair (u k) Y = if k = i then 1 else if k = j then (if b then -1 else 1) else 0

theorem Evaluates.tail {b : Bool} (h : Evaluates u i j b Y)
    (hl : (i::j::l).Pairwise (· < ·)) : ∀ k ∈ l, pair (u k) Y = 0 := by
  obtain ⟨hi,hj⟩ := List.pairwise_cons.mp hl
  intro k hk
  exact (h k).trans (by rw [ite_eq_right (hi k (.tail _ hk)).ne',
    ite_eq_right ((List.pairwise_cons.mp hj).1 k hk).ne'])

theorem Evaluates.sum_cases (h : Evaluates u i j false Y)
    (hl : (i::j::l).Pairwise (· < ·)) (ha : OnList alt u (i::j::l) a) :
    (pair a Y = 2 ∧ a = u i + u j) ∨ pair a Y = 1 ∨
      (pair a Y = 0 ∧ (a = u i - u j ∨ OnList alt u l a)) := by
  have hz := h.tail hl
  obtain ⟨hi,hj⟩ := List.pairwise_cons.mp hl
  have pi : pair (u i) Y = 1 := (h i).trans (ite_eq_left rfl)
  have pj : pair (u j) Y = 1 := by rw [h j,ite_eq_right (hi j (.head _)).ne',ite_eq_left rfl]; rfl
  rw [OnList.cons hi,OnList.cons (List.pairwise_cons.mp hj).1] at ha
  rcases ha with ⟨-,rfl⟩|⟨k,hk,b,rfl⟩|⟨-,rfl⟩|⟨k,hk,b,rfl⟩|ht
  · exact .inr (.inl pi)
  · rcases List.mem_cons.mp hk with rfl|hk
    · cases b
      · exact .inl ⟨by rw [add_pair,pi,pm_pair,pj]; rfl,rfl⟩
      exact .inr (.inr ⟨by rw [add_pair,pi,pm_pair,pj]; rfl, .inl (sub_eq_add_neg _ _).symm⟩)
    exact .inr (.inl (by simp [add_pair,pi,pm_pair,hz k hk]))
  · exact .inr (.inl pj)
  · exact .inr (.inl (by simp [add_pair,pj,pm_pair,hz k hk]))
  exact .inr (.inr ⟨ht.zero_pair hz,.inr ht⟩)

def CorrectPairs (u : Fin n → CharTwo.Lattice m)
    (y : CharTwo.Lattice m → CharTwo.Lattice m) (S : Finset (CharTwo.Lattice m)) : Prop :=
  ∀ {i j : Fin n}, i < j → ∀ b, u i + pm b (u j) ∈ S →
    Evaluates u i j b (y (u i + pm b (u j)))

def cut (y : CharTwo.Lattice m → CharTwo.Lattice m)
    (S : Finset (CharTwo.Lattice m)) (a : CharTwo.Lattice m) :=
  S.filter (fun b => pair b (y a) = 0)

theorem highest_pair (hl : (i::j::l).Pairwise (· < ·))
    (hS : ∀ a, a ∈ S ↔ OnList alt u (i::j::l) a) (hp : CorrectPairs u y S) :
    Highest S (u i + u j) ∧
      Highest (cut y S (u i + u j)) (u i - u j) ∧
      ∀ a, a ∈ cut y (cut y S (u i + u j)) (u i - u j) ↔ OnList alt u l a := by
  have hi := (List.pairwise_cons.mp hl).1
  have hj := (List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).1
  have ij := hi j (.head _)
  have both (b) : u i + pm b (u j) ∈ S :=
    (hS _).mpr (.inr ⟨i,.head _,j,.tail _ (.head _),ij,b,rfl⟩)
  have hp₁ : Evaluates u i j false (y (u i + u j)) := hp ij false (both false)
  have hp₂ : Evaluates u i j true (y (u i - u j)) := by
    rw [sub_eq_add_neg]
    exact hp ij true (both true)
  have plus : pair (u i + u j) (y (u i + u j)) = 2 := by
    rw [add_pair,hp₁ i,hp₁ j,ite_eq_left rfl,ite_eq_right ij.ne',ite_eq_left rfl]
    rfl
  have minus : pair (u i - u j) (y (u i - u j)) = 2 := by
    rw [sub_pair,hp₂ i,hp₂ j,ite_eq_left rfl,ite_eq_right ij.ne',ite_eq_left rfl]
    rfl
  have aux (a) : a ∈ cut y S (u i + u j) ↔ a = u i - u j ∨ OnList alt u l a := by
    rw [cut,Finset.mem_filter,hS]
    constructor
    · rintro ⟨ha,hz⟩
      rcases hp₁.sum_cases hl ha with ⟨h,_⟩|h|⟨_,h⟩
      · omega
      · omega
      exact h
    rintro (rfl|ht)
    · refine ⟨(hS _).mp (by rw [sub_eq_add_neg]; exact both true),?_⟩
      rw [sub_pair,hp₁ i,hp₁ j,ite_eq_left rfl,ite_eq_right ij.ne',ite_eq_left rfl]
      rfl
    exact ⟨(OnList.cons hi _).mpr (.inr (.inr ((OnList.cons hj _).mpr
      (.inr (.inr ht))))),ht.zero_pair (hp₁.tail hl)⟩
  refine ⟨highest_by (both false) (y (u i + u j)) ?_,
    highest_by ((aux _).mpr (.inl rfl)) (y (u i - u j)) ?_,?_⟩
  · intro a ha
    rw [plus]
    rcases hp₁.sum_cases hl ((hS a).mp ha) with ⟨h,rfl⟩|h|⟨h,_⟩
    · exact ⟨by omega,fun _ => rfl⟩
    · exact ⟨by omega,fun e => (by omega : False).elim⟩
    exact ⟨by omega,fun e => (by omega : False).elim⟩
  · intro a ha
    rw [minus]
    rcases (aux _).mp ha with rfl|ht
    · exact ⟨by omega,fun _ => rfl⟩
    rw [ht.zero_pair (hp₂.tail hl)]
    exact ⟨le_rfl,fun e => (by omega : False).elim⟩
  intro a
  rw [cut,Finset.mem_filter,aux]
  refine ⟨?_,fun ht => ⟨.inr ht,ht.zero_pair (hp₂.tail hl)⟩⟩
  rintro ⟨rfl|ht,hz⟩
  · omega
  exact ht

#print axioms highest_pair
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
