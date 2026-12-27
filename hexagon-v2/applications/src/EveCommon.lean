import EveCommonMarks

/-! Simultaneous dense and paired embedding theorem with one ambient choice. -/
noncomputable section
namespace EveCommon
open Char2Atlas QuotAtlas FrobBridge CharTwo CharTwo.AffineGroup
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {B : G.Flag}

/-- All ambient witnesses precede every mark and embedding. The dense
application uses the same paired family at the corresponding involution. -/
theorem simultaneous_embeddings (red : G.Reductive) (d : B.Data) :
    ∃ (_ : d.RootGroups) (C : Untwist K G.T →+ Untwist K G.T)
      (D : Untwist K G.H →+ Untwist K G.H)
      (P : coneM red →+ coneM red) (Q : involutionM red →+ involutionM red),
      Ambient red d C D P Q ∧
      ∃ (u : Base.Splits d (G.tateUntwist red.smooth) C)
        (b : Base.Splits d (coneActionM red) P) (c : Base.Splits d (involutionActionM red) Q)
        (marks : ∀ x : Null G, RealizedPair red d D b c x)
        (pairs : ∀ x, PairAt (marks x)), ∀ p : d.RootGroups, DenseAt u pairs p := by
  let s := FrobBridge.simultaneous_sheaves red d
  let tates := s.choose_spec
  let cups := tates.choose_spec
  let cones := cups.choose_spec
  let groups := cones.choose_spec
  have charts := groups.choose_spec
  have lie := charts.2.2.2.2
  have maps := lie.2.2.2
  have bases := maps.2.2.2
  have marks := bases.choose_spec.choose_spec.choose_spec
  have pairs := fun x => at_pair (marks.2 x)
  refine ⟨s.choose,tates.choose,cups.choose,cones.choose,groups.choose,
    ⟨charts.1,charts.2.1,charts.2.2.1,charts.2.2.2.1,
      lie.1,lie.2.1,lie.2.2.1,maps.1,maps.2.1,maps.2.2.1⟩,
    bases.choose,bases.choose_spec.choose,bases.choose_spec.choose_spec.choose,
    marks.2,pairs,fun p => ?_⟩
  have row := marks.1 p
  exact at_dense bases.choose maps.1 pairs p row.choose row.choose_spec.1
    row.choose_spec.2.choose row.choose_spec.2.choose_spec

#print axioms simultaneous_embeddings
end EveCommon
end
