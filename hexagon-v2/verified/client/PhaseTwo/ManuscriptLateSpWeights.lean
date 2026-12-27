import PhaseTwo.ManuscriptLateSpDiagram

/-! # Theorem 12.6, the vector weights on a C component

Elementary consecutive differences give the entire character lattice,
including in ranks one and two.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}
open CharTwo.PhaseTwo.AC
open CharTwo.Symbol CharTwo.Highest CharTwo.AstraSprint.Lines
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open Orthogonal (Slot Space Model vec mate e f)
variable {lam α : F.P} {p : d.RootGroups}

theorem up_all {P : Fin n → Prop} (hn : 0 < n) (h : P (initial hn))
    (hs : ∀ i j, i.val + 1 = j.val → P i → P j) (i : Fin n) : P i := by
  suffices ∀ k : ℕ, ∀ i : Fin n, i.val ≤ k → P i from this i.val i le_rfl
  intro k
  induction k with
  | zero =>
    intro i hi
    rwa [show i = initial hn by apply Fin.ext; simp only [initial]; omega]
  | succ k ih =>
    intro i hi
    by_cases he : i.val = 0
    · rwa [show i = initial hn by exact Fin.ext he]
    exact hs ⟨i.val-1,by omega⟩ i (by dsimp; omega) (ih _ (by dsimp; omega))

theorem down_all {P : Fin n → Prop} (hn : 0 < n) (h : P (finalIndex hn))
    (hs : ∀ i j, i.val + 1 = j.val → P j → P i) (i : Fin n) : P i := by
  suffices ∀ k : ℕ, ∀ i : Fin n, n-1-i.val ≤ k → P i from this _ i le_rfl
  intro k
  induction k with
  | zero =>
    intro i hi
    rwa [show i = finalIndex hn by apply Fin.ext; simp only [finalIndex]; omega]
  | succ k ih =>
    intro i hi
    by_cases he : i.val = n - 1
    · rwa [show i = finalIndex hn by exact Fin.ext he]
    exact hs i ⟨i.val+1,by omega⟩ rfl (ih _ (by dsimp; omega))

theorem forward {X : Type} (hn : 0 < n) (f : Fin n → X → X) (a : X) :
    ∃ v : Fin n → X, v (initial hn) = a ∧ ∀ i j, i.val+1 = j.val → v j = f i (v i) := by
  let t : ℕ → X := Nat.rec a (fun i x => if hi : i < n then f ⟨i,hi⟩ x else x)
  refine ⟨fun i => t i.val,rfl,fun i j hij => ?_⟩
  change t j.val = f i (t i.val)
  rw [← hij]
  exact dite_eq_left i.isLt

theorem backward {X : Type} (hn : 0 < n) (f : Fin n → X → X) (a : X) :
    ∃ v : Fin n → X, v (finalIndex hn) = a ∧ ∀ i j, i.val+1 = j.val → v i = f i (v j) := by
  let t : ℕ → X := Nat.rec a (fun i x => f ⟨n-2-i,by omega⟩ x)
  refine ⟨fun i => t (n-1-i.val),?_,fun i j hij => ?_⟩
  · change t (n-1-(n-1)) = a
    rw [Nat.sub_self]
    rfl
  change t (n-1-i.val) = f i (t (n-1-j.val))
  rw [show n-1-i.val = (n-1-j.val) + 1 by omega]
  change f ⟨n-2-(n-1-j.val),by omega⟩ _ = _
  rw [show (⟨n-2-(n-1-j.val),by omega⟩ : Fin n) = i by apply Fin.ext; dsimp; omega]

namespace Chain
variable (c : Chain d n)

def weight (a : Slot n) : F.P := if a.2 then c.u a.1 else -c.u a.1

theorem positive (i : Fin n) : c.weight (f i) = c.u i := rfl
theorem negative (i : Fin n) : c.weight (e i) = -c.u i := rfl


theorem top : Fundamental d (c.s (initial c.size)) (c.u (initial c.size)) := by
  intro a
  obtain ⟨i,rfl⟩ := c.s.surjective a
  by_cases h : initial c.size = i
  · subst i
    rw [c.eval,ite_eq_left rfl]
    simp [delta]
  rw [c.eval,ite_eq_right (c.s.injective.ne h),delta,
    ite_eq_right (fun he => h (Fin.ext he)),
    ite_eq_right (by simp [initial] : i.val + 1 ≠ (initial c.size).val),sub_zero]

theorem pair_self (i : Fin n) : Lattice.pair (c.u i) (d.coroot (c.s i).val) = 1 := by
  rw [c.eval]
  simp [delta]

theorem pair_first {i j : Fin n} (_h : i.val+1 = j.val) :
    Lattice.pair (c.u i) (d.coroot (c.s i).val) = 1 := c.pair_self i

theorem pair_next {i j : Fin n} (h : i.val+1 = j.val) :
    Lattice.pair (c.u j) (d.coroot (c.s i).val) = -1 := by
  rw [c.eval,delta,ite_eq_right (by omega : j.val ≠ i.val),ite_eq_left h,zero_sub]

theorem injective : Function.Injective c.weight := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hi := congrArg (fun x => Lattice.pair x (d.coroot (c.s i).val)) h
  have hj := congrArg (fun x => Lattice.pair x (d.coroot (c.s j).val)) h
  rcases lt_trichotomy i j with h'|rfl|h'
  · have hz : delta i j = 0 := by
      rw [delta,ite_eq_right (by omega),ite_eq_right (by omega),sub_zero]
    cases a <;> cases b <;> simp [weight,neg_pair,c.pair_self,c.eval i j,hz] at hj
  · cases a <;> cases b <;> simp [weight,neg_pair,c.pair_self] at hi ⊢
  have hz : delta j i = 0 := by
    rw [delta,ite_eq_right (by omega),ite_eq_right (by omega),sub_zero]
  cases a <;> cases b <;> simp [weight,neg_pair,c.pair_self,c.eval j i,hz] at hi

theorem generation {U : Submodule ℤ F.P} (hu : ∀ i, c.u i ∈ U) (a : F.P) : a ∈ U := by
  let V := U.map (restriction d)
  have hh (i : Fin n) : Pi.single (c.s i) 1 ∈ V := by
    refine up_all (P := fun i => Pi.single (c.s i) 1 ∈ V) c.size ?_ ?_ i
    · refine ⟨c.u (initial c.size),hu _,?_⟩
      funext j
      obtain ⟨j,rfl⟩ := c.s.surjective j
      change Lattice.pair _ _ = _
      rw [c.top,Pi.single_apply]
      split <;> split <;> first | rfl | grind
    intro j k hj h
    have he : Pi.single (c.s k) 1 = restriction d (c.u k) + Pi.single (c.s j) 1 := by
      funext t
      obtain ⟨t,rfl⟩ := c.s.surjective t
      rw [Pi.add_apply]
      change _ = Lattice.pair _ _ + _
      simp only [c.eval,delta,Pi.single_apply,Equiv.apply_eq_iff_eq,Fin.ext_iff]
      split_ifs <;> omega
    rw [he]
    exact V.add_mem ⟨c.u k,hu k,rfl⟩ h
  have ha : restriction d a ∈ V := by
    have he : restriction d a = ∑ i, restriction d a i • (Pi.single i 1 : Node d → ℤ) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [he]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨i,rfl⟩ := c.s.surjective j
    exact V.smul_mem _ (hh i)
  obtain ⟨b,hb,he⟩ := ha
  exact c.coords.1 he ▸ hb

end Chain
end
end PhaseTwo.ManuscriptLate.Sp
