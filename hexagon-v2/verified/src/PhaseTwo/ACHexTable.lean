import PhaseTwo.ACMiddle

/-! # Extremal regular functions on the hexagon -/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


variable {s m : Node d} {p : d.RootGroups} {f : Vec A}

structure HexTable (p : d.RootGroups) (s m : Node d) (f : Vec A) : Prop where
  s7 : StringEdge (rootAt p s) 1 (f 7) (f 6)
  s5 : StringEdge (rootAt p s) 2 (f 5) (f 2)
  s1 : StringEdge (rootAt p s) 1 (f 1) (f 0)
  m6 : StringEdge (rootAt p m) 1 (f 6) (f 5)
  m2 : StringEdge (rootAt p m) 1 (f 2) (f 1)
  m7 : Neutral (rootAt p m) (f 7)
  m0 : Neutral (rootAt p m) (f 0)

structure HexFamily (p : d.RootGroups) (s m : Node d) (f : Vec A) : Prop where
  minor : F.Minor (shortTop s m) (f 7)
  weight : ∀ n, SectionWeight d (shortTop s m) (hexWeight s m n) (f n)
  table : HexTable p s m f
  z3 : f 3 = 0
  z4 : f 4 = 0

theorem Hexagon.family (h : Hexagon d s m) (red : G.Reductive) (p : d.RootGroups) :
    ∃ f, HexFamily p s m f := by
  have hd := h.fundamental.dominant red
  let x7 := principalMinor red F d (shortTop s m) hd
  let x6 := G.regularL (rootAt p s).n x7
  let x5 := G.regularL (rootAt p m).n x6
  have h7 : Extreme d (shortTop s m) (shortTop s m) x7 := principal_extreme red hd
  obtain ⟨h6,s7⟩ := h7.step red (rootAt p s) (node_root s) h.top_s
  rw [shortTop,add_sub_cancel_right] at h6
  change Extreme d (shortTop s m) (s.val + m.val) x6 at h6
  obtain ⟨h5,m6⟩ := h6.step red (rootAt p m) (node_root m)
    (by rw [add_pair,h.sm,diag_pair]; decide)
  rw [add_sub_cancel_right] at h5
  change Extreme d (shortTop s m) s.val x5 at h5
  obtain ⟨x2,h2,s5⟩ := h.quadratic red p h5
  let x1 := G.regularL (rootAt p m).n x2
  let x0 := G.regularL (rootAt p s).n x1
  obtain ⟨h1,m2⟩ := h2.step red (rootAt p m) (node_root m)
    (by rw [neg_pair,h.sm,neg_neg])
  rw [show -s.val - m.val = -(s.val+m.val) by abel] at h1
  change Extreme d (shortTop s m) (-(s.val + m.val)) x1 at h1
  obtain ⟨h0,s1⟩ := h1.step red (rootAt p s) (node_root s)
    (by rw [neg_pair,add_pair,diag_pair,h.ms]; decide)
  rw [show -(s.val+m.val) - s.val = -shortTop s m by unfold shortTop; abel] at h0
  change Extreme d (shortTop s m) (-shortTop s m) x0 at h0
  have m7 := h7.fixed red (rootAt p m) (node_root m) h.top_m
  have m0 := h0.fixed red (rootAt p m) (node_root m) (by rw [neg_pair,h.top_m,neg_zero])
  have hw0 : SectionWeight d (shortTop s m) 0 0 := ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  let f : Vec A := ![x0,x1,x2,0,0,x5,x6,x7]
  refine ⟨f,principalMinor_spec red F d _ hd,?_,⟨s7,s5,s1,m6,m2,m7,m0⟩,rfl,rfl⟩
  intro n
  fin_cases n
  · exact h0.toSectionWeight
  · exact h1.toSectionWeight
  · exact h2.toSectionWeight
  · exact hw0
  · exact hw0
  · exact h5.toSectionWeight
  · exact h6.toSectionWeight
  exact h7.toSectionWeight

theorem hex_lesser (red : G.Reductive) (n : Fin 8) (hne : n ≠ 7) :
    hexWeight s m n ≠ shortTop s m := by
  intro he
  have hh := congrArg d.height he
  have hadd (x y : F.P) : d.height (x+y) = d.height x + d.height y := add_pair _ _ _
  have hneg (x : F.P) : d.height (-x) = -d.height x := neg_pair _ _
  fin_cases n <;>
    simp [hexWeight,shortTop,hadd,hneg,d.height_zero,d.simple_height red s.property,
      d.simple_height red m.property] at hh hne

theorem HexFamily.initial (h : HexFamily p s m f) (red : G.Reductive) :
    evaluate (1 : G.Point K) f = lastVector K := by
  funext n
  by_cases he : n = 7
  · subst n
    rw [evaluate,Point.one_eval,Algebra.algebraMap_self_apply,h.minor.norm]
    rfl
  have hh := (h.weight n).at_one (hex_lesser red n he)
  rw [evaluate,hh]
  fin_cases n <;> simp [lastVector] at he ⊢

end
end CharTwo.PhaseTwo.AC
