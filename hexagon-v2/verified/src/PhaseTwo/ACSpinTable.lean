import PhaseTwo.ACProfiles

/-! # The extremal sections of the eight-dimensional module -/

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


variable {i m j k : Node d} {p : d.RootGroups} {f : Vec A}

structure SpinTable (p : d.RootGroups) (i m j k : Node d) (f : Vec A) : Prop where
  i7 : StringEdge (rootAt p i) 1 (f 7) (f 6)
  i1 : StringEdge (rootAt p i) 1 (f 1) (f 0)
  m6 : StringEdge (rootAt p m) 1 (f 6) (f 5)
  m2 : StringEdge (rootAt p m) 1 (f 2) (f 1)
  j5 : StringEdge (rootAt p j) 1 (f 5) (f 4)
  j3 : StringEdge (rootAt p j) 1 (f 3) (f 2)
  k5 : StringEdge (rootAt p k) 1 (f 5) (f 3)
  k4 : StringEdge (rootAt p k) 1 (f 4) (f 2)
  i2 : i ≠ j → Neutral (rootAt p i) (f 2)
  i3 : i ≠ j → Neutral (rootAt p i) (f 3)
  i4 : i ≠ j → Neutral (rootAt p i) (f 4)
  i5 : i ≠ j → Neutral (rootAt p i) (f 5)
  m0 : Neutral (rootAt p m) (f 0)
  m3 : Neutral (rootAt p m) (f 3)
  m4 : Neutral (rootAt p m) (f 4)
  m7 : Neutral (rootAt p m) (f 7)
  j0 : i ≠ j → Neutral (rootAt p j) (f 0)
  j1 : i ≠ j → Neutral (rootAt p j) (f 1)
  j6 : i ≠ j → Neutral (rootAt p j) (f 6)
  j7 : i ≠ j → Neutral (rootAt p j) (f 7)
  k0 : Neutral (rootAt p k) (f 0)
  k1 : Neutral (rootAt p k) (f 1)
  k6 : Neutral (rootAt p k) (f 6)
  k7 : Neutral (rootAt p k) (f 7)

structure SpinFamily (p : d.RootGroups) (i m j k : Node d) (lam : F.P) (f : Vec A) : Prop where
  minor : F.Minor lam (f 7)
  extreme : ∀ n, Extreme d lam (spinWeights i m j k lam n) (f n)
  table : SpinTable p i m j k f

theorem SpinFrame.table (fr : SpinFrame d i m j k) (red : G.Reductive)
    (hl : Fundamental d i lam) (h : ∀ n, Extreme d lam (spinWeights i m j k lam n) (f n))
    (i7 : StringEdge (rootAt p i) 1 (f 7) (f 6))
    (i1 : StringEdge (rootAt p i) 1 (f 1) (f 0))
    (m6 : StringEdge (rootAt p m) 1 (f 6) (f 5))
    (m2 : StringEdge (rootAt p m) 1 (f 2) (f 1))
    (j5 : StringEdge (rootAt p j) 1 (f 5) (f 4))
    (j3 : StringEdge (rootAt p j) 1 (f 3) (f 2))
    (k5 : StringEdge (rootAt p k) 1 (f 5) (f 3))
    (k4 : StringEdge (rootAt p k) 1 (f 4) (f 2)) :
    SpinTable p i m j k f := by
  have t := fr.profiles hl
  refine ⟨i7,i1,m6,m2,j5,j3,k5,k4,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e
    exact (h 2).fixed red _ (node_root i) (by simpa [coincide,e] using t.p2.first)
  · intro e
    exact (h 3).fixed red _ (node_root i) (by simpa [coincide,e] using t.p3.first)
  · intro e
    exact (h 4).fixed red _ (node_root i) (by simpa [coincide,e] using t.p4.first)
  · intro e
    exact (h 5).fixed red _ (node_root i) (by simpa [coincide,e] using t.p5.first)
  · exact (h 0).fixed red _ (node_root m) t.p0.middle
  · exact (h 3).fixed red _ (node_root m) t.p3.middle
  · exact (h 4).fixed red _ (node_root m) t.p4.middle
  · exact (h 7).fixed red _ (node_root m) t.p7.middle
  · intro e
    exact (h 0).fixed red _ (node_root j) (by simpa [coincide,e] using t.p0.third)
  · intro e
    exact (h 1).fixed red _ (node_root j) (by simpa [coincide,e] using t.p1.third)
  · intro e
    exact (h 6).fixed red _ (node_root j) (by simpa [coincide,e] using t.p6.third)
  · intro e
    exact (h 7).fixed red _ (node_root j) (by simpa [coincide,e] using t.p7.third)
  · exact (h 0).fixed red _ (node_root k) t.p0.fourth
  · exact (h 1).fixed red _ (node_root k) t.p1.fourth
  · exact (h 6).fixed red _ (node_root k) t.p6.fourth
  · exact (h 7).fixed red _ (node_root k) t.p7.fourth

theorem SpinFrame.family (fr : SpinFrame d i m j k) (red : G.Reductive) (p : d.RootGroups)
    (hl : Fundamental d i lam) : ∃ f : Vec A, SpinFamily p i m j k lam f := by
  have t := fr.profiles hl
  let x7 := principalMinor red F d lam (hl.dominant red)
  let x6 := G.regularL (rootAt p i).n x7
  let x5 := G.regularL (rootAt p m).n x6
  let x4 := G.regularL (rootAt p j).n x5
  let x3 := G.regularL (rootAt p k).n x5
  let x2 := G.regularL (rootAt p k).n x4
  let x1 := G.regularL (rootAt p m).n x2
  let x0 := G.regularL (rootAt p i).n x1
  have h7 : Extreme d lam (spinWeights i m j k lam 7) x7 :=
    principal_extreme red (hl.dominant red)
  obtain ⟨h6,i7⟩ := h7.step red (rootAt p i) (node_root i) t.p7.first
  change Extreme d lam (spinWeights i m j k lam 6) x6 at h6
  obtain ⟨h5,m6⟩ := h6.step red (rootAt p m) (node_root m) t.p6.middle
  change Extreme d lam (spinWeights i m j k lam 5) x5 at h5
  obtain ⟨h4,j5⟩ := h5.step red (rootAt p j) (node_root j) t.p5.third
  obtain ⟨h3,k5⟩ := h5.step red (rootAt p k) (node_root k) t.p5.fourth
  change Extreme d lam (spinWeights i m j k lam 4) x4 at h4
  change Extreme d lam (spinWeights i m j k lam 3) x3 at h3
  obtain ⟨h2,k4⟩ := h4.step red (rootAt p k) (node_root k) t.p4.fourth
  change Extreme d lam (spinWeights i m j k lam 2) x2 at h2
  have j3 := (h3.step red (rootAt p j) (node_root j) t.p3.third).2
  have hz : Lattice.pair k.val (d.coroot j.val) = 0 := by
    rw [entry_pair,ite_eq_right (Ne.symm fr.jk),(off_zero j k).mp fr.zero_jk,sub_zero]
  have he : G.regularL (rootAt p j).n x3 = x2 :=
    corner red (rootAt p j) (rootAt p k) (node_root k) hz x5
  rw [he] at j3
  obtain ⟨h1,m2⟩ := h2.step red (rootAt p m) (node_root m) t.p2.middle
  change Extreme d lam (spinWeights i m j k lam 1) x1 at h1
  obtain ⟨h0,i1⟩ := h1.step red (rootAt p i) (node_root i) t.p1.first
  change Extreme d lam (spinWeights i m j k lam 0) x0 at h0
  let f : Vec A := ![x0,x1,x2,x3,x4,x5,x6,x7]
  have h (n : Fin 8) : Extreme d lam (spinWeights i m j k lam n) (f n) := by
    fin_cases n
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  exact ⟨f,principalMinor_spec red F d lam (hl.dominant red),h,
    fr.table red hl h i7 i1 m6 m2 j5 j3 k5 k4⟩

end
end CharTwo.PhaseTwo.AC
