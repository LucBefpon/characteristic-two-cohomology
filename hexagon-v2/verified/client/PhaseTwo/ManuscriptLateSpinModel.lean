import PhaseTwo.ManuscriptLateSpinSeparation
import PhaseTwo.ManuscriptLateSpHom

/-! # Corollaries 12.4 and 12.5, retaining the regular vector representation

Use the two constructions from the proof of Theorem 12.6 and keep
the action, the regular square roots and the simple-root labels.
-/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
open CharTwo.Highest CharTwo.AstraSprint.Lines CharTwo.Extension.FaceData
namespace Chain
variable (c : Chain d n) {x y : Fin n → A} {p : d.RootGroups}

theorem produce (red : G.Reductive) (hd : Metric.Detected d) (hx : c.Upper p x) (hy : c.Lower p y)
    (hend : Handles (rootAt p (c.s (last c.size))) (pick x y)) :
    ∃ M : Model G n, VectorWeights M d c.weight := by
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
  exact model red p c.injective (fun _ => rfl) c.twice (c.no_double hd) he hz hg

theorem produceB (red : G.Reductive) (p : d.RootGroups) (hd : Metric.Detected d) (h : c.EndB) :
    ∃ M : Model G n, VectorWeights M d c.weight := by
  obtain ⟨x,hx⟩ := c.upper red p
  have he := hx.extreme (last c.size)
  rw [← h.endRoot] at he
  obtain ⟨w,hw,ht⟩ := quadratic_last red p (c.nonzero _) (c.lengths h) he
  rw [h.endRoot] at hw
  obtain ⟨y,hy',hy⟩ := c.lower red p hw (edge_ne ht (hx.ne _))
  apply c.produce red hd hx hy
  rw [← hy'] at ht
  apply short (a := f (last c.size)) ht
  intro a hf he
  exact c.fixed red hx hy a (by rw [h.endPair,ite_eq_right (outside_pair hf he)])

theorem produceD (red : G.Reductive) (p : d.RootGroups) (hd : Metric.Detected d) (h : c.EndD) :
    ∃ M : Model G n, VectorWeights M d c.weight := by
  let i := prev c.size
  let j := last c.size
  have hij : i.val+1 = j.val := prev_last c.size
  have hn : i ≠ j := by omega
  let r := rootAt p (c.s i)
  let q := rootAt p (c.s j)
  have hi : Lattice.pair (c.u i) (d.coroot (c.s j).val) = 1 := by
    rw [h.endPair,ite_eq_left rfl,ite_eq_right hn,add_zero]
  have hj : Lattice.pair (c.u j) (d.coroot (c.s j).val) = 1 := by
    rw [h.endPair,ite_eq_right hn.symm,ite_eq_left rfl,zero_add]
  obtain ⟨x,hx⟩ := c.upper red p
  obtain ⟨hw,ht⟩ := (hx.extreme i).step red q (node_root _) hi
  rw [show c.u i - (c.s j).val = -c.u j by rw [h.endRoot]; change c.u i - (c.u i+c.u j) = _; abel] at hw
  obtain ⟨y,hy',hy⟩ := c.lower red p hw (edge_ne ht (hx.ne _))
  have hz : Lattice.pair (c.s j).val (d.coroot (c.s i).val) = 0 := by
    rw [h.endRoot,add_pair,c.pair_first hij,c.pair_next hij,add_neg_cancel]
  have hc : y i = G.regularL q.n (x j) := by
    rw [hy.step i j hij,hx.step i j hij,hy']
    exact corner red r q (node_root _) hz (x i)
  have ht' := ((hx.extreme j).step red q (node_root _) hj).2
  rw [← hc] at ht'
  rw [← hy'] at ht
  apply c.produce red hd hx hy
  apply long (a := f i) (b := e j) (by simp [e,f])
    (fun he => hn (congrArg Prod.fst he)) ht ht'
  intro a hf he hg hh
  exact c.fixed red hx hy a (by rw [h.endPair,ite_eq_right (outside_pair hf hg),
    ite_eq_right (outside_pair hh he),add_zero])


end Chain

structure Vector (d : F.Data) (n : ℕ) (alt : Bool) where
  red : G.Reductive
  rank : d.RootRank
  nd : d.NoDouble
  c : Diagram d n alt
  V : Model G n
  weights : VectorWeights V d c.weight
  w : Space n A
  sq : ∀ a, w a ^ 2 = V.defectColumn a

theorem vectors (c : Diagram d n alt) (red : G.Reductive) (hd : Metric.Detected d) :
    Nonempty (Vector d n alt) := by
  obtain ⟨rank,nd⟩ := root_structure K G red F d
  let := red.domain
  have h : ∃ M : Model G n, VectorWeights M d c.weight := by
    cases alt
    · exact c.produceB red (rank.rootGroups nd) hd (c.B rfl)
    exact c.produceD red (rank.rootGroups nd) hd (c.D rfl)
  obtain ⟨M,hM⟩ := h
  choose w hw using hM.square red
  exact ⟨⟨red,rank,nd,c,M,hM,w,hw⟩⟩

namespace Vector
variable (M : Vector d n alt)

def p : d.RootGroups :=
  let := M.red.domain
  M.rank.rootGroups M.nd

theorem lines : M.p.RootSpaces := by
  let := M.red.domain
  exact M.rank.spaces M.nd

abbrev sep := G.separating_of_smooth M.red.smooth

def P (x : G.lie) (a b : Slot n) := G.jetCovector (M.V.mat (mate b) a) x
def v (x : G.lie) (a : Slot n) := G.jetCovector (M.w (mate a)) x
def t := (F.T.dChar M.c.character).comp (d.weightProj 0)

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
