import PhaseTwo.ManuscriptLateDiagramFan

/-! # Theorem 12.6, realizing a Cartan table on an entire component

A finite address table identifies all vertices and checks the entries.
Closure under adjacency uses the full list of neighbors at every vertex.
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

structure Table (R : CartanSystem n) (w : Fin m → ℤ) (l : Fin m → ℕ) where
  code : Fin n → Address m
  valid : ∀ i, (code i).2 ≤ l (code i).1
  separate : ∀ i j, (code i).2 = (code j).2 → (0 < (code i).2 → (code i).1 = (code j).1) → i = j
  origin : ∃ i, (code i).2 = 0
  all : ∀ k, ∀ t : Fin (l k), ∃ i, code i = (k,t.val+1)
  rows : ∀ i j, entry w (code i) (code j) = R.C i j

structure Component (d : F.Data) (R : CartanSystem n) where
  node : Fin n → Node d
  injective : Function.Injective node
  closed : ∀ i y, 0 < off d (node i) y → ∃ j, node j = y
  entries : ∀ i j, cartan d (node i) (node j) = R.C i j

namespace Fan
variable (f : Fan s p m) {R : CartanSystem n}

theorem covers (t : Table R f.weight f.extent) (k : Fin m) (j : ℕ) (hj : j ≤ (f.arm k).len) :
    ∃ i, f.atNode (t.code i) = (f.arm k).a j := by
  cases j with
  | zero =>
    obtain ⟨i,h⟩ := t.origin
    exact ⟨i,by rw [atNode,h,Ray.zero,Ray.zero]⟩
  | succ j =>
    obtain ⟨i,h⟩ := t.all k ⟨j,hj⟩
    exact ⟨i,by rw [h]; rfl⟩

theorem adjacent (t : Table R f.weight f.extent) (i : Fin n) (y : Node d)
    (hy : 0 < off d (f.atNode (t.code i)) y) : ∃ j, f.atNode (t.code j) = y := by
  have hv := t.valid i
  generalize t.code i = a at hv hy
  obtain ⟨k,j⟩ := a
  change j ≤ (f.arm k).len at hv
  change 0 < off d ((f.arm k).a j) y at hy
  cases j with
  | zero =>
    rw [Ray.zero] at hy
    obtain ⟨r,rfl⟩ := f.full y hy
    exact f.covers t r 1 (f.arm r).pos
  | succ j =>
    rcases (f.arm k).all j hv _ hy with rfl|⟨h,rfl⟩
    · exact f.covers t _ _ (by omega)
    exact f.covers t _ _ h

variable [IsAlgClosed K]

theorem component (hs : d.RootSupport) {w : Fin m → ℤ} {l : Fin m → ℕ}
    (hw : f.weight = w) (hl : f.extent = l) (t : Table R w l) :
    Nonempty (Component d R) := by
  subst w l
  refine ⟨⟨fun i => f.atNode (t.code i),?_,f.adjacent t,?_⟩⟩
  · intro i j he
    have h := f.unique (t.valid i) (t.valid j) he
    exact t.separate i j h.1 h.2
  intro i j
  exact (f.cartan_entry hs _ _ (t.valid i) (t.valid j)).trans (t.rows i j)

end Fan
end
end PhaseTwo.ManuscriptLate.Diagram
