import PhaseTwo.OrbitFieldStabilizerMotion

/-! # A test on either rational dense representative for the absolute type criterion -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
variable {p : Null G} {q : Invol G}

theorem dense_cone_test (hp : Dense red p) : ConeTest red p ↔ DerivedCover.Absolute red := by
  let L := AlgebraicClosure K
  let x := extendNull red L p
  have h : Pair (red.extendField L) x (expPoint (red.extendField L) x) := SquarePair.exponential _ _
  exact (cone_test red h).trans (dense_extension_iff red L h ((dense_extend L red p).mpr hp))

theorem dense_invol_extend (L : Type) [Field L] [Algebra K L] [CharP L 2] (q : Invol G) :
    DenseInvol (red.extendField L) (extendGroup L q) ↔ DenseInvol red q := by
  let := (Geometric.reductions (R := L) red).2
  exact orbit_injective (G.scalarI_extends L)
    (G.scalarI_point L red.smooth) (extendGroup_apply L q)

theorem dense_group_test (hq : DenseInvol red q) : GroupTest red q ↔ DerivedCover.Absolute red := by
  let L := AlgebraicClosure K
  let y := extendGroup L q
  have h : Pair (red.extendField L) (psiPoint (red.extendField L) y) y := SquarePair.logarithm _ _
  exact (group_test red h).trans (dense_extension_iff red L h
    ((dense_group _ h).mpr ((dense_invol_extend red L q).mpr hq)))

theorem dense_pair_test (hp : Pair red p q) (hd : Dense red p) : List.TFAE [
    DerivedCover.Absolute red, ConeTest red p, GroupTest red q, Fixes p q,
    (G.model.ad p.val).ker = (diffOp q.val).ker, EqualStabilizers red p q,
    (LieStab red p).ideal = (GroupStab red q).ideal] := by
  tfae_have 1 ↔ 2 := (dense_cone_test red hd).symm
  tfae_have 2 ↔ 3 := (paired_tests red hp).out 1 2
  tfae_have 2 ↔ 4 := paired_cone red hp
  tfae_have 2 ↔ 5 := (paired_tests red hp).out 1 5
  tfae_have 2 ↔ 6 := (paired_tests red hp).out 1 7
  tfae_have 2 ↔ 7 := (paired_tests red hp).out 1 6
  tfae_finish

theorem absolute_all (h : DerivedCover.Absolute red) :
    (∀ p, ConeTest red p) ∧ (∀ q, GroupTest red q) := by
  let L := AlgebraicClosure K
  constructor
  · intro p
    let x := extendNull red L p
    have hp : Pair (red.extendField L) x (expPoint (red.extendField L) x) := SquarePair.exponential _ _
    exact (cone_test red hp).mpr ((all_iff red).mp h L _ _ hp)
  intro q
  let y := extendGroup L q
  have hq : Pair (red.extendField L) (psiPoint (red.extendField L) y) y := SquarePair.logarithm _ _
  exact (group_test red hq).mpr ((all_iff red).mp h L _ _ hq)

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
theorem split_all (hs : SplitField.Marked G L) : List.TFAE [
    DerivedCover.Absolute red, ∀ p, ConeTest red p, ∀ q, GroupTest red q,
    ∃ p, Dense red p ∧ ConeTest red p, ∃ q, DenseInvol red q ∧ GroupTest red q] := by
  obtain ⟨p,q,hp,hq,_⟩ := dense_split red hs
  tfae_have 1 → 2 := fun h => (absolute_all red h).1
  tfae_have 1 → 3 := fun h => (absolute_all red h).2
  tfae_have 2 → 4 := fun h => ⟨p,hp,h p⟩
  tfae_have 3 → 5 := fun h => ⟨q,hq,h q⟩
  tfae_have 4 → 1 := fun ⟨_,hd,h⟩ => (dense_cone_test red hd).mp h
  tfae_have 5 → 1 := fun ⟨_,hd,h⟩ => (dense_group_test red hd).mp h
  tfae_finish

theorem split_pair [PerfectRing K 2] (hs : SplitField.Marked G L) :
    ∃ (p : Null G) (q : Invol G), Dense red p ∧ DenseInvol red q ∧ Pair red p q ∧
      (Fixes p q ↔ DerivedCover.Absolute red) := by
  obtain ⟨p,_,hp,_⟩ := dense_split red hs
  have h : Pair red p (LineField.exp red p) := exp_paired _ _
  exact ⟨p,_,hp,(dense_group red h).mp hp,h,dense_iff red h hp⟩

end
end PhaseTwo.OrbitFieldStabilizer
