import PhaseTwo.ManuscriptLateOrthogonalMiddle

/-! # Theorem 12.6, the consecutive vector weights in types B and D -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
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
variable {lam α : F.P} {p : d.RootGroups}

def first (hn : 3 ≤ n) : Fin n := ⟨0,by omega⟩
def last (hn : 3 ≤ n) : Fin n := ⟨n-1,by omega⟩
def prev (hn : 3 ≤ n) : Fin n := ⟨n-2,by omega⟩

theorem prev_last (hn : 3 ≤ n) : (prev hn).val + 1 = (last hn).val := by
  unfold prev last
  dsimp
  omega

structure Chain (d : F.Data) (n : ℕ) where
  size : 3 ≤ n
  s : Fin n ≃ Node d
  u : Fin n → F.P
  top : Fundamental d (s (first size)) (u (first size))
  root : ∀ i j, i.val + 1 = j.val → (s i).val = u i - u j
  eval : ∀ i j, i.val + 1 = j.val → ∀ l, Lattice.pair (u l) (d.coroot (s i).val) =
    (if l = i then 1 else 0) - (if l = j then 1 else 0)

theorem up_all {P : Fin n → Prop} (hn : 3 ≤ n) (h : P (first hn))
    (hs : ∀ i j, i.val + 1 = j.val → P i → P j) (i : Fin n) : P i := by
  suffices ∀ k : ℕ, ∀ i : Fin n, i.val ≤ k → P i from this i.val i le_rfl
  intro k
  induction k with
  | zero =>
    intro i hi
    rwa [show i = first hn by apply Fin.ext; simp only [first]; omega]
  | succ k ih =>
    intro i hi
    by_cases he : i.val = 0
    · rwa [show i = first hn by exact Fin.ext he]
    exact hs ⟨i.val-1,by omega⟩ i (by dsimp; omega) (ih _ (by dsimp; omega))

theorem down_all {P : Fin n → Prop} (hn : 3 ≤ n) (h : P (last hn))
    (hs : ∀ i j, i.val + 1 = j.val → P j → P i) (i : Fin n) : P i := by
  suffices ∀ k : ℕ, ∀ i : Fin n, n-1-i.val ≤ k → P i from this _ i le_rfl
  intro k
  induction k with
  | zero =>
    intro i hi
    rwa [show i = last hn by apply Fin.ext; simp only [last]; omega]
  | succ k ih =>
    intro i hi
    by_cases he : i.val = n - 1
    · rwa [show i = last hn by exact Fin.ext he]
    exact hs i ⟨i.val+1,by omega⟩ rfl (ih _ (by dsimp; omega))

theorem forward {X : Type} (hn : 3 ≤ n) (f : Fin n → X → X) (a : X) :
    ∃ v : Fin n → X, v (first hn) = a ∧ ∀ i j, i.val+1 = j.val → v j = f i (v i) := by
  let t : ℕ → X := Nat.rec a (fun i x => if hi : i < n then f ⟨i,hi⟩ x else x)
  refine ⟨fun i => t i.val,rfl,fun i j hij => ?_⟩
  change t j.val = f i (t i.val)
  rw [← hij]
  exact dite_eq_left i.isLt

theorem backward {X : Type} (hn : 3 ≤ n) (f : Fin n → X → X) (a : X) :
    ∃ v : Fin n → X, v (last hn) = a ∧ ∀ i j, i.val+1 = j.val → v i = f i (v j) := by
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

theorem pair_first {i j : Fin n} (h : i.val + 1 = j.val) :
    Lattice.pair (c.u i) (d.coroot (c.s i).val) = 1 := by
  rw [c.eval i j h,ite_eq_left rfl,ite_eq_right (by omega : i ≠ j),sub_zero]

theorem pair_next {i j : Fin n} (h : i.val + 1 = j.val) :
    Lattice.pair (c.u j) (d.coroot (c.s i).val) = -1 := by
  rw [c.eval i j h,ite_eq_right (by omega : j ≠ i),ite_eq_left rfl,zero_sub]

theorem nonzero (i : Fin n) : c.u i ≠ 0 := by
  intro hu
  by_cases h : i.val+1 < n
  · have hh := c.pair_first (i := i) (j := ⟨_,h⟩) rfl
    rw [hu,zero_pair] at hh
    omega
  have hh := c.pair_next (i := ⟨i.val-1,by omega⟩) (j := i) (by have := c.size; dsimp; omega)
  rw [hu,zero_pair] at hh
  omega

end Chain
end
end PhaseTwo.ManuscriptLate.Orthogonal
