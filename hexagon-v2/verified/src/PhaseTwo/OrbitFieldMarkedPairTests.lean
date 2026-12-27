import PhaseTwo.OrbitFieldMarkedPairUniversal

/-! Finite paired tests of Theorem D on a splitting field. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint
open OrbitFieldStabilizer
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive)

namespace Representatives
variable {red} (r : Representatives red)

theorem dense_criterion {i : coneClosures red} (hd : Dense red (r.point i)) :
    List.TFAE [DerivedCover.Absolute red, Fixes (r.point i) (r.partner i),
      (G.model.ad (r.point i).val).ker = (diffOp (r.partner i).val).ker,
      EqualStabilizers red (r.point i) (r.partner i),
      LineTest (r.point i) (r.curve i),
      coneNumber red (r.point i) = 0, groupNumber red (r.partner i) = 0] := by
  have hp := r.paired i
  tfae_have 2 ↔ 1 := dense_iff red hp hd
  tfae_have 2 ↔ 3 := fixes_eq red hp
  tfae_have 2 ↔ 4 := (tests red hp).out 1 6
  tfae_have 5 ↔ 1 := dense_line_iff red _ (r.canonical i) hd
  tfae_have 6 ↔ 2 := (cone_number_zero red _).trans (paired_cone red hp)
  tfae_have 7 ↔ 2 := (group_number_zero red _).trans (paired_group red hp)
  tfae_finish

theorem finite_criterion (h : SplitField.Marked G L) :
    List.TFAE [DerivedCover.Absolute red, ∀ i, Fixes (r.point i) (r.partner i),
      ∀ i, EqualStabilizers red (r.point i) (r.partner i),
      ∀ i, LineTest (r.point i) (r.curve i),
      ∀ i, coneNumber red (r.point i) = 0, ∀ i, groupNumber red (r.partner i) = 0] := by
  obtain ⟨i,hd,_⟩ := r.dense_label h
  tfae_have 1 → 2 := fun ha j => KernelField.of_absolute red (r.paired j) ha
  tfae_have 2 → 1 := fun hh => ((r.dense_criterion hd).out 2 1).mp (hh i)
  tfae_have 2 → 3 := fun hh j => stabilizers_of_fixes red (r.paired j) (hh j)
  tfae_have 3 → 1 := fun hh => ((r.dense_criterion hd).out 4 1).mp (hh i)
  tfae_have 1 → 4 := fun ha j => (line_test red _ (r.canonical j)).mp
    (KernelField.of_absolute red (value_one red _ (r.canonical j)) ha)
  tfae_have 4 → 1 := fun hh => ((r.dense_criterion hd).out 5 1).mp (hh i)
  tfae_have 2 → 5 := fun hh j =>
    ((cone_number_zero red _).trans (paired_cone red (r.paired j))).mpr (hh j)
  tfae_have 5 → 1 := fun hh => ((r.dense_criterion hd).out 6 1).mp (hh i)
  tfae_have 2 → 6 := fun hh j =>
    ((group_number_zero red _).trans (paired_group red (r.paired j))).mpr (hh j)
  tfae_have 6 → 1 := fun hh => ((r.dense_criterion hd).out 7 1).mp (hh i)
  tfae_finish

end Representatives

end
end PhaseTwo.OrbitFieldMarkedPair
