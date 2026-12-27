import PhaseTwo.ManuscriptLateSpinIsomorphism

/-! # Corollaries 12.4 and 12.5, simple simply connected groups of types B and D -/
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
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}
open Minors (Letter)
open CharTwo.ExtensionA204.ConcreteExamples
variable {r : ℕ} {p : Pf.Mat n K} {w : SO.Vec n K}
open CharTwo.AstraSprint.Lines
open Spin (parameter Cover equation)
open SO (RankPoint Locus locusIdeal)
open Pf (Polys evaluation)
open CharTwo.DegreeTable CharTwo.Extension.Rigidity

theorem full (hx : G.rsq x = 0) : M.On n x :=
  ⟨hx,SO.top_rank K ((M.square_iff x).mp hx).1⟩

theorem odd_rank (hx : G.rsq x = 0) (ha : alt = true) (ho : Odd n) : (M.op x).rank ≤ n-1 := by
  have h := SO.rank_point_iff.mp (M.projects (M.full hx))
  suffices Pf.Cuts (n-1) alt (M.matrix x) (M.row x) from
    (SO.rank_point_iff.mpr this).2.2.2
  refine ⟨h.toMatrixRelations,fun I hi => ?_,h.alternating⟩
  by_cases hn : n < I.card
  · exact h.rank I hn
  have hv : Minors.Grass.line (M.row x) = 0 := by
    rw [h.alternating ha]
    exact Pf.line_zero
  rw [Pf.extended,hv,zero_mul,add_zero]
  exact (Pf.vector_solves h.alt).odd (by rwa [show I.card = n by omega])

include M in
theorem source : IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone := by
  have hn := M.c.size
  by_cases h : alt = true → Even n
  · exact M.cone_of_bound (r := n) (by omega) le_rfl h (fun _ hx => (M.full hx).2)
  push Not at h
  obtain ⟨j,hj⟩ := h.2
  exact M.cone_of_bound (r := n-1) (by omega) (by omega) (fun _ => ⟨j,by omega⟩)
    (fun _ hx => M.odd_rank hx h.1 ⟨j,hj⟩)

end Vector
open CharTwo.DegreeTable CharTwo.Extension.Rigidity

theorem vectors_B (hs : DerivedCover.Semisimple G) (hc : DerivedCover.SimplyConnected G) (hn : 3 ≤ n)
    (ht : HasType d (typeB n)) : Nonempty (Vector d n false) := by
  have h := ManuscriptNormal.coordinates hs hc d
  obtain ⟨c,he⟩ := chainB hn ht h
  exact vectors ⟨c,fun _ => he,(fun h => by cases h),h⟩ hs.reductive
    (detected hs.reductive ht (Metric.oddRowsB hn))

theorem vectors_D (hs : DerivedCover.Semisimple G) (hc : DerivedCover.SimplyConnected G) (hn : 3 ≤ n)
    (ht : HasType d (typeD n hn)) : Nonempty (Vector d n true) := by
  have h := ManuscriptNormal.coordinates hs hc d
  obtain ⟨c,he⟩ := chainD hn ht h
  exact vectors ⟨c,(fun h => by cases h),fun _ => he,h⟩ hs.reductive
    (detected hs.reductive ht (Metric.oddRowsD hn))

theorem source_B (hs : DerivedCover.Semisimple G) (hc : DerivedCover.SimplyConnected G) (hn : 3 ≤ n)
    (ht : HasType d (typeB n)) : IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone :=
  (vectors_B hs hc hn ht).some.source

theorem source_D (hs : DerivedCover.Semisimple G) (hc : DerivedCover.SimplyConnected G) (hn : 3 ≤ n)
    (ht : HasType d (typeD n hn)) : IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone :=
  (vectors_D hs hc hn ht).some.source

end
end PhaseTwo.ManuscriptLate.Orthogonal
