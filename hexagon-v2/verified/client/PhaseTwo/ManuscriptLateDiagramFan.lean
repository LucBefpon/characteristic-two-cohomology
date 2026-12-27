import PhaseTwo.ManuscriptLateDiagramBound

/-! # Theorem 12.6, the Cartan entries on a family of branches

Index each vertex by a branch and a distance. Distance zero denotes the
same central vertex on every branch. Only its outgoing entries can have
multiplicity greater than one.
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

abbrev Address (m : ℕ) := Fin m × ℕ

structure Fan (s : Slope d) (p : Node d) (m : ℕ) where
  arm : Fin m → Ray s p
  distinct : Function.Injective (fun i => (arm i).a 1)
  full : ∀ y, 0 < off d p y → ∃ i, (arm i).a 1 = y

def entry (w : Fin m → ℤ) (a b : Address m) : ℤ :=
  if a.2 = 0 then
    if b.2 = 0 then 2 else if b.2 = 1 then -w b.1 else 0
  else if b.2 = 0 then
    if a.2 = 1 then -1 else 0
  else if a.1 = b.1 then
    if a.2 = b.2 then 2 else if a.2 + 1 = b.2 ∨ b.2 + 1 = a.2 then -1 else 0
  else 0

namespace Fan
variable (f : Fan s p m)

def weight (k : Fin m) := off d p ((f.arm k).a 1)
def extent (k : Fin m) := (f.arm k).len
def atNode (a : Address m) := (f.arm a.1).a a.2

theorem unique {a b : Address m} (ha : a.2 ≤ f.extent a.1) (hb : b.2 ≤ f.extent b.1)
    (he : f.atNode a = f.atNode b) : a.2 = b.2 ∧ (0 < a.2 → a.1 = b.1) := by
  obtain ⟨hh,h⟩ := (f.arm a.1).common (f.arm b.1) ha hb he
  exact ⟨hh,fun h₁ => f.distinct (h h₁)⟩

variable [IsAlgClosed K]

theorem cartan_entry (hs : d.RootSupport) (a b : Address m)
    (ha : a.2 ≤ f.extent a.1) (hb : b.2 ≤ f.extent b.1) :
    cartan d (f.atNode a) (f.atNode b) = entry f.weight a b := by
  obtain ⟨k,i⟩ := a
  obtain ⟨l,j⟩ := b
  change i ≤ (f.arm k).len at ha
  change j ≤ (f.arm l).len at hb
  simp only [atNode,entry]
  rw [off_entry]
  cases i with
  | zero =>
    rw [(f.arm k).zero]
    cases j with
    | zero => simp [(f.arm l).zero,off_diag]
    | succ j =>
      have hn : p ≠ (f.arm l).a (j+1) := fun h =>
        ((f.arm l).below (by omega) hb).ne (congrArg s.v h.symm)
      rw [ite_eq_right hn,(f.arm l).center hs hb]
      by_cases hj : j = 0 <;> simp [weight,hj]
  | succ i =>
    cases j with
    | zero =>
      rw [(f.arm l).zero]
      have hn : (f.arm k).a (i+1) ≠ p := fun h =>
        ((f.arm k).below (by omega) ha).ne (congrArg s.v h)
      have he := (f.arm k).path hs ha (Nat.zero_le _)
      rw [(f.arm k).zero] at he
      rw [ite_eq_right hn,he]
      by_cases hi : i = 0 <;> simp [hi,Ne.symm]
    | succ j =>
      by_cases hkl : k = l
      · subst l
        rw [(f.arm k).path hs ha hb]
        simp only [(f.arm k).self_eq ha hb,Nat.succ_ne_zero,ite_false,ite_true]
        split_ifs <;> omega
      have hn : (f.arm k).a (i+1) ≠ (f.arm l).a (j+1) :=
        fun h => hkl (f.distinct (((f.arm k).common (f.arm l) ha hb h).2 (by omega)))
      rw [ite_eq_right hn,(f.arm k).apart (f.arm l) hs ha hb (fun h => hkl (f.distinct h))]
      simp [hkl]

end Fan
end
end PhaseTwo.ManuscriptLate.Diagram
