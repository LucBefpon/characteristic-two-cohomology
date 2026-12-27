import PhaseTwo.ManuscriptLateOrthogonalFamily
import PhaseTwo.ManuscriptLateOrthogonalWeights

/-! # Theorem 12.6, assembling the vector representation

Only the last simple root depends on the type. The first two
consecutive differences detect the nonzero quadratic obstruction.
-/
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

def pick (x y : Fin n → A) (a : Slot n) := if a.2 then x a.1 else y a.1

theorem outside_pair {a : Slot n} {i : Fin n} (hf : a ≠ f i) (he : a ≠ e i) :
    a.1 ≠ i := by
  obtain ⟨j,_|_⟩ := a
  · exact fun h => he (congrArg e h)
  exact fun h => hf (congrArg f h)

namespace Chain
variable (c : Chain d n)
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
variable {x y : Fin n → A}

theorem fixed (red : G.Reductive) (hx : c.Upper p x) (hy : c.Lower p y)
    (a : Slot n) {i : Fin n} (he : Lattice.pair (c.u a.1) (d.coroot (c.s i).val) = 0) :
    Neutral (rootAt p (c.s i)) (pick x y a) := by
  obtain ⟨j,_|_⟩ := a
  · exact (hy.extreme j).fixed red _ (node_root _) (by rw [neg_pair,he,neg_zero])
  exact (hx.extreme j).fixed red _ (node_root _) he

theorem along (red : G.Reductive) (hx : c.Upper p x) (hy : c.Lower p y)
    {i j : Fin n} (h : i.val+1 = j.val) :
    Handles (rootAt p (c.s i)) (pick x y) := by
  apply long (a := f i) (b := f j) (fun he => (by omega : i ≠ j) (congrArg Prod.fst he))
    (by simp [mate_f,e,f]) (hx.edge i j h) (hy.edge i j h)
  intro a hf hg he hh
  exact c.fixed red hx hy _ (by rw [c.eval i j h,ite_eq_right (outside_pair hf he),
    ite_eq_right (outside_pair hg hh),sub_zero])

theorem conclude (red : G.Reductive) (hd : Metric.Detected d) (hx : c.Upper p x) (hy : c.Lower p y)
    (hend : Handles (rootAt p (c.s (last c.size))) (pick x y)) :
    ¬ IsReduced (A ⧸ Inversion.equations G.σ) := by
  have he : ∀ a : Slot n, Extreme d c.highest (c.weight a) (pick x y a) := by
    rintro ⟨i,_|_⟩
    · exact hy.extreme i
    exact hx.extreme i
  have hz : ∀ a : Slot n, pick x y a ≠ 0 := by
    rintro ⟨i,_|_⟩
    · exact hy.ne i
    exact hx.ne i
  have hg : ∀ a, Handles (rootAt p a) (pick x y) := by
    intro a
    obtain ⟨i,rfl⟩ := c.s.surjective a
    by_cases hi : i.val+1 < n
    · exact c.along red hx hy (i := i) (j := ⟨_,hi⟩) rfl
    rw [show i = last c.size by apply Fin.ext; simp only [last]; omega]
    exact hend
  obtain ⟨_,hM⟩ := model red p c.injective (fun _ => rfl) c.twice (c.no_double hd) he hz hg
  have hn := c.size
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  exact hM.nonreduced red p (c.s i) (c.s j)
    (show i < j from Nat.zero_lt_succ _) (show j < k from Nat.lt_succ_self _)
    (c.eval i j rfl) (c.eval j k rfl)

end Chain
end
end PhaseTwo.ManuscriptLate.Orthogonal
