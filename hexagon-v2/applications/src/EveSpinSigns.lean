import EveSpinChamber

/-! Root signs, the moving roots and the obstruction set of the given prefix reversal. -/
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
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
variable {w : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice m}

theorem pm_ne {a : CharTwo.Lattice m} (h : a ≠ 0) (b : Bool) : pm b a ≠ 0 := by
  cases b
  · exact h
  exact neg_ne_zero.mpr h

theorem pm_neg (b : Bool) (a : CharTwo.Lattice m) : pm b (-a) = -pm b a := by
  cases b <;> rfl

theorem pm_flip (b : Bool) (a : CharTwo.Lattice m) : -pm b a = pm (!b) a := by
  cases b <;> simp [pm]

theorem map_pm {l : ℕ} (e : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice l)
    (b : Bool) (a : CharTwo.Lattice m) : e (pm b a) = pm b (e a) := by
  cases b
  · rfl
  exact map_neg _ _

theorem pm_pair (b : Bool) (a y : CharTwo.Lattice m) :
    pair (pm b a) y = if b then -pair a y else pair a y := by
  cases b
  · rfl
  exact neg_pair _ _

theorem Axes.no_neg (h : Axes u) (i : Fin n) : u i ≠ -u i := by
  obtain ⟨y,hy⟩ := h i
  intro e
  have q := congrArg (fun x => pair x y) e
  simp [neg_pair,hy] at q

theorem Prefix.short_iff (hs : Prefix u r w) (h : Axes u) (i : Fin n) :
    w (u i) = -u i ↔ i.val < r := by
  rw [hs i]
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (h.no_neg i) (by assumption)

theorem Prefix.long_iff (hs : Prefix u r w) (h : Axes u) {i j : Fin n} (ij : i < j)
    (b : Bool) : w (u i + pm b (u j)) = -(u i + pm b (u j)) ↔ j.val < r := by
  rw [map_add,map_pm,hs i,hs j,show -(u i + pm b (u j)) = -u i + -pm b (u j) by abel]
  by_cases hj : j.val < r
  · rw [ite_eq_left (show i.val < r by omega),ite_eq_left hj,pm_neg]
    exact iff_of_true rfl hj
  rw [ite_eq_right hj]
  obtain ⟨y,hy⟩ := h j
  refine iff_of_false (fun he => ?_) hj
  have q := congrArg (fun x => pair x y) he
  split_ifs at q <;> simp [add_pair,neg_pair,pm_pair,hy,ij.ne] at q <;> split at q <;> omega

theorem Prefix.positive (hs : Prefix u r w) {a : CharTwo.Lattice m} (ha : Pos alt u a) :
    w a = a ∨ Pos alt u (-w a) := by
  rcases ha with ⟨hf,i,rfl⟩|⟨i,j,ij,b,rfl⟩
  · rw [hs i]
    split
    · exact .inr (.inl ⟨hf,i,neg_neg _⟩)
    exact .inl rfl
  rw [map_add,map_pm,hs i,hs j]
  by_cases hi : i.val < r
  · rw [ite_eq_left hi]
    right
    right
    refine ⟨i,j,ij,?_⟩
    split
    · exact ⟨b,by rw [pm_neg]; abel⟩
    exact ⟨!b,by rw [← pm_flip]; abel⟩
  rw [ite_eq_right hi,ite_eq_right (show ¬j.val < r by omega)]
  exact .inl rfl

theorem Pos.coordinate {a : CharTwo.Lattice m} (ha : Pos alt u a) (h : Axes u) :
    ∃ (i : Fin n) (y : CharTwo.Lattice m), (∀ j, pair (u j) y = if j = i then 2 else 0) ∧ pair a y = 2 := by
  rcases ha with ⟨-,i,rfl⟩|⟨i,j,ij,b,rfl⟩
  · obtain ⟨y,hy⟩ := h i
    exact ⟨i,y,hy,by rw [hy,ite_eq_left rfl]⟩
  obtain ⟨y,hy⟩ := h i
  exact ⟨i,y,hy,by simp [add_pair,pm_pair,hy,ij.ne']⟩

theorem Prefix.four (hs : Prefix u r w) {i : Fin n} {y : CharTwo.Lattice m}
    (hy : ∀ j, pair (u j) y = if j = i then 2 else 0)
    {a : CharTwo.Lattice m} (ha : Pos alt u a ∨ Pos alt u (-a)) :
    4 ∣ pair (a + w a) y := by
  have single (j : Fin n) : 4 ∣ pair (u j + w (u j)) y := by
    rw [hs j]
    split <;> simp only [add_pair,neg_pair,hy] <;> split <;> decide
  have step (x : CharTwo.Lattice m) (hx : Pos alt u x) : 4 ∣ pair (x + w x) y := by
    rcases hx with ⟨-,j,rfl⟩|⟨j,k,_,b,rfl⟩
    · exact single j
    rw [map_add,map_pm,add_add_add_comm,add_pair]
    apply dvd_add (single j)
    cases b
    · exact single k
    change 4 ∣ pair (-u k + -w (u k)) y
    rw [show -u k + -w (u k) = -(u k + w (u k)) by abel,neg_pair]
    exact dvd_neg.mpr (single k)
  rcases ha with hp|hn
  · exact step _ hp
  have he := step _ hn
  rwa [map_neg,show -a + -w a = -(a + w a) by abel,neg_pair,dvd_neg] at he

variable [IsAlgClosed K] [Algebra.FiniteType K A]
variable {u : Fin n → J.P} {v : J.P ≃ₗ[ℤ] J.P}

theorem Slots.omega_empty (h : Slots π J.T o u) (red : G.Reductive) (hp : CentralIsogeny π)
    (h₂ : Axes u) (hs : Prefix u r v) (d : J.Data) : Omega d v = ∅ := by
  have shape (a) (ha : a ∈ d.signedRoots) : Pos alt u a ∨ Pos alt u (-a) := by
    obtain ⟨ha,x,hx,hw⟩ := (d.signed_roots red a).mp ha
    exact h.shape red hp ha hx hw
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨hf,b,hb,rfl,_,_⟩ := (mem_Omega d).mp ha
  have ha' := shape _ (Finset.mem_filter.mp hf).1
  rcases ha' with ha'|ha'
  · obtain ⟨i,y,hy,he⟩ := ha'.coordinate h₂
    have q := hs.four hy (shape _ hb)
    rw [he] at q
    omega
  obtain ⟨i,y,hy,he⟩ := ha'.coordinate h₂
  have q := hs.four hy (shape _ hb)
  rw [neg_pair] at he
  omega

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Based.signs (h : Based alt d u) (hs : Prefix u r v) :
    ∀ a ∈ d.roots, v a = a ∨ -v a ∈ d.roots := by
  intro a ha
  exact (hs.positive ((h a).mp ha)).imp_right (h _).mpr

#print axioms Prefix.short_iff
#print axioms Prefix.long_iff
#print axioms Slots.omega_empty
#print axioms Based.signs
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
