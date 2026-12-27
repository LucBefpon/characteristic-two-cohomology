import PhaseTwo.ManuscriptLateSpWeights

/-! # Theorem 12.6, constructing the symplectic vector representation

The first fundamental section and the simple reflections give a
string through both signs of every vector weight. At the last node
the single transvection has linear parameter.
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
open Orthogonal
namespace Chain
variable (c : Chain d n)

abbrev highest : F.P := c.u (initial c.size)

def operator (p : d.RootGroups) (i : Fin n) : A → A :=
  fun a => G.regularL (rootAt p (c.s i)).n a

variable [IsAlgClosed K]

structure Upper (p : d.RootGroups) (x : Fin n → A) : Prop where
  extreme : ∀ i, Extreme d c.highest (c.u i) (x i)
  ne : ∀ i, x i ≠ 0
  step : ∀ i j : Fin n, i.val + 1 = j.val → x j = c.operator p i (x i)
  edge : ∀ i j : Fin n, i.val + 1 = j.val →
    StringEdge (rootAt p (c.s i)) 1 (x i) (x j)

structure Lower (p : d.RootGroups) (x : Fin n → A) : Prop where
  extreme : ∀ i, Extreme d c.highest (-c.u i) (x i)
  ne : ∀ i, x i ≠ 0
  step : ∀ i j : Fin n, i.val + 1 = j.val → x i = c.operator p i (x j)
  edge : ∀ i j : Fin n, i.val + 1 = j.val →
    StringEdge (rootAt p (c.s i)) 1 (x j) (x i)

variable [CharP K 2] [Algebra.FiniteType K A]

theorem upper (red : G.Reductive) (p : d.RootGroups) :
    ∃ x : Fin n → A, c.Upper p x := by
  let h := c.top.dominant red
  obtain ⟨x,h0,hx⟩ := forward c.size (c.operator p) (principalMinor red F d c.highest h)
  have hu : ∀ i, Extreme d c.highest (c.u i) (x i) ∧ x i ≠ 0 := by
    refine up_all (P := fun i => Extreme d c.highest (c.u i) (x i) ∧ x i ≠ 0) c.size ?_ ?_
    · rw [h0]
      refine ⟨principal_extreme red h,fun hz => ?_⟩
      have he := (principalMinor_spec red F d c.highest h).norm
      rw [hz,map_zero] at he
      exact zero_ne_one he
    intro i j hij hi
    rw [hx i j hij]
    obtain ⟨he,ht⟩ := hi.1.step red (rootAt p (c.s i)) (node_root _) (c.pair_first hij)
    rw [show c.u i - (c.s i).val = c.u j by rw [c.root i j hij]; abel] at he
    exact ⟨he,edge_ne ht hi.2⟩
  refine ⟨x,fun i => (hu i).1,fun i => (hu i).2,hx,fun i j hij => ?_⟩
  rw [hx i j hij]
  exact ((hu i).1.step red _ (node_root _) (c.pair_first hij)).2

theorem lower (red : G.Reductive) (p : d.RootGroups) {w : A}
    (he : Extreme d c.highest (-c.u (finalIndex c.size)) w) (hne : w ≠ 0) :
    ∃ x : Fin n → A, x (finalIndex c.size) = w ∧ c.Lower p x := by
  obtain ⟨x,h0,hx⟩ := backward c.size (c.operator p) w
  have hu : ∀ i, Extreme d c.highest (-c.u i) (x i) ∧ x i ≠ 0 := by
    refine down_all (P := fun i => Extreme d c.highest (-c.u i) (x i) ∧ x i ≠ 0) c.size ?_ ?_
    · rw [h0]
      exact ⟨he,hne⟩
    intro i j hij hj
    rw [hx i j hij]
    obtain ⟨h,ht⟩ := hj.1.step red (rootAt p (c.s i)) (node_root _)
      (by rw [neg_pair,c.pair_next hij,neg_neg])
    rw [show -c.u j - (c.s i).val = -c.u i by rw [c.root i j hij]; abel] at h
    exact ⟨h,edge_ne ht hj.2⟩
  refine ⟨x,h0,fun i => (hu i).1,fun i => (hu i).2,hx,fun i j hij => ?_⟩
  rw [hx i j hij]
  exact ((hu j).1.step red _ (node_root _) (by rw [neg_pair,c.pair_next hij,neg_neg])).2


theorem strings (red : G.Reductive) (p : d.RootGroups) :
    ∃ x y : Fin n → A, c.Upper p x ∧ c.Lower p y ∧
      StringEdge (rootAt p (c.s (finalIndex c.size))) 1
        (x (finalIndex c.size)) (y (finalIndex c.size)) := by
  obtain ⟨x,hx⟩ := c.upper red p
  let l := finalIndex c.size
  obtain ⟨he,ht⟩ := (hx.extreme l).step red (rootAt p (c.s l)) (node_root _) (c.pair_self l)
  rw [show c.u l - (c.s l).val = -c.u l by rw [c.endRoot]; abel] at he
  obtain ⟨y,hy,h⟩ := c.lower red p he (edge_ne ht (hx.ne l))
  exact ⟨x,y,hx,h,by rw [hy]; exact ht⟩

end Chain
end
end PhaseTwo.ManuscriptLate.Sp
