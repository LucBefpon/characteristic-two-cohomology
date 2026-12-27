import PhaseTwo.ManuscriptLateComponents
import PhaseTwo.ACSubdiagramSelect
import CharTwo.DegreeTableBridge

/-! # Theorem 12.6, the branches at a row of sum three

The strict positive vector for the Cartan matrix decreases along each
branch. At every step the preceding neighbor leaves room for at most one
further simple edge. No classification of root systems is assumed.
-/
namespace PhaseTwo.ManuscriptLate.Diagram
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.DegreeTable
open CharTwo.Extension.FaceData PhaseTwo.ManuscriptLate.SymplecticBlocks
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {s : Slope d} {p x y : Node d} {m n : ℕ}

structure Ray (s : Slope d) (p : Node d) where
  len : ℕ
  pos : 0 < len
  a : ℕ → Node d
  zero : a 0 = p
  lower : ∀ i, i < len → s.v (a (i+1)) < s.v (a i)
  parent : ∀ i, i < len → off d (a (i+1)) (a i) = 1
  child : ∀ i, i+1 < len → off d (a (i+1)) (a (i+2)) = 1
  all : ∀ i, i < len → ∀ y, 0 < off d (a (i+1)) y →
    y = a i ∨ i+1 < len ∧ y = a (i+2)

namespace Ray

def stop (hp : s.v x < s.v p) (he : off d x p = 1)
    (h : ∀ y, 0 < off d x y → y = p) : Ray s p where
  len := 1
  pos := by decide
  a := fun i => Nat.casesOn i p (fun _ => x)
  zero := rfl
  lower i hi := by obtain rfl : i = 0 := by omega
                   exact hp
  parent i hi := by obtain rfl : i = 0 := by omega
                    exact he
  child _ hi := by omega
  all i hi y hy := by
    obtain rfl : i = 0 := by omega
    exact .inl (h y hy)

def join (q : Ray s x) (hp : s.v x < s.v p) (he : off d x p = 1)
    (he' : off d x (q.a 1) = 1) (h : ∀ y, 0 < off d x y → y = p ∨ y = q.a 1) :
    Ray s p where
  len := q.len + 1
  pos := Nat.succ_pos _
  a := fun i => Nat.casesOn i p q.a
  zero := rfl
  lower i hi := by
    cases i with
    | zero => exact (congrArg s.v q.zero).trans_lt hp
    | succ i => exact q.lower i (Nat.lt_of_succ_lt_succ hi)
  parent i hi := by
    cases i with
    | zero => exact (congrArg (fun z => off d z p) q.zero).trans he
    | succ i => exact q.parent i (Nat.lt_of_succ_lt_succ hi)
  child i hi := by
    cases i with
    | zero => exact (congrArg (fun z => off d z (q.a 1)) q.zero).trans he'
    | succ i => exact q.child i (Nat.lt_of_succ_lt_succ hi)
  all i hi y hy := by
    cases i with
    | zero =>
      change 0 < off d (q.a 0) y at hy
      rw [q.zero] at hy
      exact (h y hy).imp id fun h' => ⟨Nat.succ_lt_succ q.pos,h'⟩
    | succ i =>
      exact (q.all i (Nat.lt_of_succ_lt_succ hi) y hy).imp id
        fun h' => ⟨Nat.succ_lt_succ h'.1,h'.2⟩

variable [IsAlgClosed K]

theorem trace (hs : d.RootSupport) (hp : s.v x < s.v p) (he : off d x p = 1) :
    ∃ q : Ray s p, q.a 1 = x := by
  generalize hx : (s.v x).toNat = n
  induction n using Nat.strong_induction_on generalizing x p with
  | ind n ih =>
    by_cases hy : ∃ y, y ≠ p ∧ 0 < off d x y
    case neg => exact ⟨stop hp he (fun z hz => Classical.byContradiction fun hn => hy ⟨z,hn,hz⟩),rfl⟩
    obtain ⟨y,hne,hy⟩ := hy
    obtain ⟨hr,hv⟩ := s.remainder hs (i := x) (j := p) (by rw [he,one_mul]; exact hp)
    have hy' := hv y hne hy
    obtain ⟨hxy,hu⟩ := low_unique hs hr (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩) hy
    have hlt : (s.v y).toNat < n := by have := s.pos y; omega
    obtain ⟨q,hq⟩ := ih _ hlt hy' (s.rising hs ((off_pos hs).mp hy) hy') rfl
    refine ⟨join q hp he (by rwa [hq]) ?_,q.zero⟩
    intro z hz
    rw [hq]
    exact or_iff_not_imp_left.mpr fun hn => Classical.byContradiction fun hn' =>
      hz.ne' (hu _ (Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩) hn')

end Ray
end
end PhaseTwo.ManuscriptLate.Diagram
