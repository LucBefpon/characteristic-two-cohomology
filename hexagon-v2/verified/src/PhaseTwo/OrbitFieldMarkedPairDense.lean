import PhaseTwo.OrbitFieldMarkedPairFixed
import PhaseTwo.OrbitFieldStabilizer

/-! Dense paired representatives without a perfectness hypothesis. -/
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
open OrbitFieldStabilizer CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] (red : G.Reductive) {x : Null (G.extendField L)}

theorem dense_split (h : SplitField.Marked G L) :
    ∃ (p : Null G) (q : Invol G), Dense red p ∧ DenseInvol red q ∧ Pair red p q ∧
      (∃! φ, Canonical red p φ) := by
  obtain ⟨z,_,_,hd⟩ := exists_dense (red.extendField L)
  obtain ⟨p,q,hp,hφ,hf⟩ := (marked_reps red h z).forms
  have hu := (forms_dense red hf).mp hd
  exact ⟨p,q,hu,(dense_group red hp).mp hu,hp,hφ⟩

theorem split_pair (h : SplitField.Marked G L) :
    ∃ (p : Null G) (q : Invol G), Dense red p ∧ DenseInvol red q ∧ Pair red p q ∧
      (Fixes p q ↔ DerivedCover.Absolute red) := by
  obtain ⟨p,q,hd,hq,hp,_⟩ := dense_split red h
  exact ⟨p,q,hd,hq,hp,dense_iff red hp hd⟩

theorem split_line (h : SplitField.Marked G L) :
    ∃ (p : Null G) (φ : (additiveLine K).Hom G), Dense red p ∧ Canonical red p φ ∧
      DenseInvol red (KernelField.value φ 1) ∧
      (LineTest p φ ↔ DerivedCover.Absolute red) := by
  obtain ⟨p,_,hd,_,_,⟨φ,hφ,_⟩⟩ := dense_split red h
  exact ⟨p,φ,hd,hφ,(dense_group red (value_one red p hφ)).mp hd,dense_line_iff red p hφ hd⟩

end
end PhaseTwo.OrbitFieldMarkedPair
