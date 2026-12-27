import PhaseTwo.ManuscriptLateOrthogonalAssembly
import PhaseTwo.ManuscriptLateNecessary

/-! # Theorem 12.6, coordinates on a simply connected C component

Order the nodes along the isolated chain, with the long root last.
The coordinate description also applies to a single node.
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

def profile (n i j : ℕ) : ℤ :=
  if i+1 = j then 1 else if j+1 = i then (if i+1 = n then 2 else 1) else 0

theorem entries [IsAlgClosed K] {l : List (Node d)} (hc : CartanChain d 2 l) :
    ∀ i j, off d (l.get i) (l.get j) = profile l.length i.val j.val := by
  induction hc with
  | one a =>
    intro i j
    have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
    have hj : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
    rw [show i = j by exact Fin.ext (hi.trans hj.symm),off_diag,hj]
    rfl
  | @two a b h h' =>
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact off_diag _ | exact h | exact h'
  | @cons a b c l h h' hf ht ih =>
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact off_diag _
      refine Fin.cases ?_ (fun j => ?_) j
      · exact h
      have hz := hf ((c::l).get j) (List.get_mem _ _)
      simpa [profile] using hz
    refine Fin.cases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa [profile] using h'
      have hz := (off_zero _ _).mp (hf ((c::l).get i) (List.get_mem _ _))
      simpa [profile] using hz
    simpa [profile] using ih i j

def delta (i j : Fin n) : ℤ :=
  (if i.val = j.val then 1 else 0) - (if j.val + 1 = i.val then 1 else 0)

def initial (hn : 0 < n) : Fin n := ⟨0,hn⟩
def finalIndex (hn : 0 < n) : Fin n := ⟨n-1,by omega⟩

structure Chain (d : F.Data) (n : ℕ) where
  size : 0 < n
  s : Fin n ≃ Node d
  u : Fin n → F.P
  coords : Function.Bijective (restriction d)
  eval : ∀ i j, Lattice.pair (u i) (d.coroot (s j).val) = delta i j
  root : ∀ i j, i.val+1 = j.val → (s i).val = u i - u j
  endRoot : (s (finalIndex size)).val = u (finalIndex size) + u (finalIndex size)

theorem chain (hn : 0 < n) (s : Fin n ≃ Node d) (hb : Function.Bijective (restriction d))
    (ht : ∀ i j, off d (s i) (s j) = profile n i.val j.val) : Nonempty (Chain d n) := by
  choose u hu using fun i => hb.2 (fun j => delta i (s.symm j))
  have he (i j) : Lattice.pair (u i) (d.coroot (s j).val) = delta i j := by
    exact (congrFun (hu i) (s j)).trans (congrArg (delta i) (s.symm_apply_apply j))
  refine ⟨⟨hn,s,u,hb,he,?_,?_⟩⟩
  · intro i j hij
    apply hb.1
    funext a
    obtain ⟨k,rfl⟩ := s.surjective a
    change cartan d (s i) (s k) = Lattice.pair _ _
    rw [off_entry,ht,sub_pair,he,he]
    simp only [Equiv.apply_eq_iff_eq,Fin.ext_iff,profile,delta]
    split_ifs <;> omega
  apply hb.1
  funext a
  obtain ⟨k,rfl⟩ := s.surjective a
  change cartan d _ _ = Lattice.pair _ _
  rw [off_entry,ht,add_pair,he]
  simp only [Equiv.apply_eq_iff_eq,Fin.ext_iff,profile,delta,finalIndex]
  split_ifs <;> omega
end
end PhaseTwo.ManuscriptLate.Sp
