import EveSpinLayers

/-! Identification of the released moving cascade as a finite set.
No ordering on an independently chosen system of root parameters is imposed. -/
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
open CharTwo.AstraSprint.Levi
variable {B₀ : Type} [CommRing B₀] [Algebra K B₀] {L : AffineGroup K B₀}
  {JL : L.Flag} {dL : JL.Data} {ι : L.Hom G} {e : JL.P ≃ₗ[ℤ] J.P} {w : J.P ≃ₗ[ℤ] J.P}

def rootsOfBlocks (u : Fin n → CharTwo.Lattice m) : List (Fin n) → Finset (CharTwo.Lattice m)
  | [] => ∅
  | [i] => {u i}
  | i :: j :: l => insert (u i + u j) (insert (u i - u j) (rootsOfBlocks u l))

variable {S : Finset (CharTwo.Lattice m)} {y : CharTwo.Lattice m → CharTwo.Lattice m}
  {l : List (Fin n)}

theorem tail_even {i j : Fin n} (he : alt = true → Even (i::j::l).length) :
    alt = true → Even l.length := by
  intro ha
  obtain ⟨k,hk⟩ := he ha
  simp only [List.length_cons] at hk
  exact ⟨k-1,by omega⟩

theorem single_odd {i : Fin n} (he : alt = true → Even [i].length) : alt = false := by
  cases alt
  · rfl
  obtain ⟨k,hk⟩ := he rfl
  change 1 = k + k at hk
  omega

theorem cascade_list (hl : l.Pairwise (· < ·)) (he : alt = true → Even l.length)
    (hS : ∀ a, a ∈ S ↔ OnList alt u l a) (hp : CorrectPairs u y S)
    (hr : ∀ a ∈ S, pair a (y a) = 2) : Cascade y S (rootsOfBlocks u l) := by
  induction l using List.twoStepInduction generalizing S with
  | nil =>
    have e : S = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha => OnList.nil _ ((hS a).mp ha))
    rw [e,rootsOfBlocks]
    exact .empty
  | singleton i =>
    have hh : ∀ a, a ∈ S ↔ a = u i := by
      intro a
      simp only [hS,OnList.one,single_odd he,true_and]
    have hs : S = {u i} := by ext a; rw [hh,Finset.mem_singleton]
    have hy := hr _ ((hh _).mpr rfl)
    rw [rootsOfBlocks,← insert_empty_eq]
    refine Cascade.step ⟨(hh _).mpr rfl,fun b hb _ => (hh _).mp hb⟩ ?_
    rw [hs]
    have e : ({u i} : Finset (CharTwo.Lattice m)).filter
        (fun b => pair b (y (u i)) = 0) = ∅ := by
      ext b
      simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      rintro ⟨rfl,h⟩
      omega
    rw [e]
    exact Cascade.empty
  | cons_cons i j l ih _ =>
    obtain ⟨hp₁,hp₂,ht⟩ := highest_pair hl hS hp
    have hsub : cut y (cut y S (u i + u j)) (u i - u j) ⊆ S :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    rw [rootsOfBlocks]
    exact Cascade.step hp₁ (Cascade.step hp₂
      (ih (List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).2 (tail_even he) ht
        (fun hij b ha => hp hij b (hsub ha)) (fun a ha => hr a (hsub ha))))

theorem map_rootsOfBlocks {p : ℕ} (e : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice p)
    (v : Fin n → CharTwo.Lattice p) (l : List (Fin n)) :
    (rootsOfBlocks (alongLevi e v) l).map e.toEquiv.toEmbedding = rootsOfBlocks v l := by
  induction l using List.twoStepInduction with
  | nil => rw [rootsOfBlocks,rootsOfBlocks,Finset.map_empty]
  | singleton i =>
    rw [rootsOfBlocks,rootsOfBlocks,Finset.map_singleton]
    exact congrArg (fun x => ({x} : Finset _)) (e.apply_symm_apply _)
  | cons_cons i j l ih _ =>
    rw [rootsOfBlocks,rootsOfBlocks,Finset.map_insert,Finset.map_insert,ih]
    simp [alongLevi]

theorem rootsOfBlocks_zero {Y : CharTwo.Lattice m}
    (hz : ∀ i ∈ l, pair (u i) Y = 0) : ∀ a ∈ rootsOfBlocks u l, pair a Y = 0 := by
  induction l using List.twoStepInduction with
  | nil => simp [rootsOfBlocks]
  | singleton i => simpa [rootsOfBlocks] using hz i (.head _)
  | cons_cons i j l ih _ =>
    rw [rootsOfBlocks]
    simp only [Finset.forall_mem_insert,add_pair,sub_pair,hz i (.head _),hz j (.tail _ (.head _)),
      zero_add,sub_self,true_and]
    exact ih (fun k hk => hz k (.tail _ (.tail _ hk)))

theorem rootsOfBlocks_step {i j : Fin n} (h : Axes u) (hl : (i::j::l).Pairwise (· < ·)) :
    u i + u j ∉ insert (u i - u j) (rootsOfBlocks u l) ∧ u i - u j ∉ rootsOfBlocks u l := by
  have hi := (List.pairwise_cons.mp hl).1
  obtain ⟨Y,hY⟩ := h i
  have hp : pair (u i) Y = 2 := (hY i).trans (ite_eq_left rfl)
  have hj : pair (u j) Y = 0 := (hY j).trans (ite_eq_right (hi j (.head _)).ne')
  have ht := rootsOfBlocks_zero (u := u) (l := l) (Y := Y)
    (fun k hk => (hY k).trans (ite_eq_right (hi k (.tail _ hk)).ne'))
  constructor
  · intro he
    rcases Finset.mem_insert.mp he with he|he
    · rw [sub_eq_add_neg,add_right_inj] at he
      exact h.no_neg j he
    have q := ht _ he
    rw [add_pair,hp,hj] at q
    contradiction
  intro he
  have q := ht _ he
  rw [sub_pair,hp,hj] at q
  contradiction

theorem rootsOfBlocks_card (h : Axes u) (hl : l.Pairwise (· < ·)) :
    (rootsOfBlocks u l).card = l.length := by
  induction l using List.twoStepInduction with
  | nil => simp [rootsOfBlocks]
  | singleton => simp [rootsOfBlocks]
  | cons_cons i j l ih _ =>
    obtain ⟨h₁,h₂⟩ := rootsOfBlocks_step h hl
    rw [rootsOfBlocks,Finset.card_insert_of_notMem h₁,Finset.card_insert_of_notMem h₂,
      ih (List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).2]
    rfl

variable [IsAlgClosed K] [Algebra.FiniteType K B₀] {u : Fin n → J.P}

theorem Slots.cascade (h : Slots π J.T o u) (h₂ : Axes u) (hb : Based alt d u)
    (hs : Prefix u r w) (hr : r ≤ n) (he : alt = true → Even r)
    (redL : L.Reductive) (hp : RootPosition d ι dL e w) :
    dL.cascade = rootsOfBlocks (alongLevi e u) (indices n r) := by
  have s := (dL.index_geometry redL).1
  apply s.component_cascade.unique
  apply (s.subsystem.cascade_iff s.positive).mp
  exact cascade_list (indices_lt _ _) (by rw [indices_length hr]; exact he)
    (moving_roots h₂ hb hs hp) (fun ij b ha => h.moving_coroot h₂ hp ij b ha)
    (fun a ha => (dL.reflection a ha).1)

theorem Slots.levi_cascade (h : Slots π J.T o u) (h₂ : Axes u) (hb : Based alt d u)
    (hs : Prefix u r w) (hr : r ≤ n) (he : alt = true → Even r)
    (redL : L.Reductive) (hp : RootPosition d ι dL e w) :
    _root_.PhaseTwo.Rep.levi_cascade dL e = rootsOfBlocks u (indices n r) ∧
      dL.cascade.card = r := by
  rw [_root_.PhaseTwo.Rep.levi_cascade,h.cascade h₂ hb hs hr he redL hp,
    map_rootsOfBlocks,rootsOfBlocks_card (h₂.pull e) (indices_lt _ _),indices_length hr]
  exact ⟨rfl,rfl⟩

#print axioms cascade_list
#print axioms rootsOfBlocks_card
#print axioms Slots.cascade
#print axioms Slots.levi_cascade
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
