import PhaseTwo.OrbitFieldMarkedPairDense

/-! Theorem D can be tested on rational pairs or rational canonical lines in a split group. -/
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

theorem rational_criteria (h : SplitField.Marked G L) : List.TFAE [
    DerivedCover.Absolute red,
    ∀ p q, Pair red p q → Fixes p q,
    ∀ p q, Pair red p q → FixesOnTests p q,
    ∀ p q, Pair red p q → EqualStabilizers red p q,
    ∀ p φ, Canonical red p φ → LineTest p φ,
    ∀ p φ, Canonical red p φ → DLine.Centralizes φ (LieStab red p),
    ∀ p φ, Canonical red p φ → DLine.Centralizes φ (GroupStab red (KernelField.value φ 1)),
    ∃ p q, Dense red p ∧ Pair red p q ∧ Fixes p q,
    ∃ p φ, Dense red p ∧ Canonical red p φ ∧ LineTest p φ] := by
  obtain ⟨p,q,hp,_,hpq,⟨φ,hφ,_⟩⟩ := dense_split red h
  tfae_have 1 → 2 := fun ha _ _ hxy => KernelField.of_absolute red hxy ha
  tfae_have 2 → 8 := fun hh => ⟨p,q,hp,hpq,hh _ _ hpq⟩
  tfae_have 8 → 1 := fun ⟨_,_,hd,hy,hf⟩ => (dense_iff red hy hd).mp hf
  tfae_have 2 ↔ 3 := ⟨fun hh x y hxy => (fixes_tests x y).mp (hh x y hxy),
    fun hh x y hxy => (fixes_tests x y).mpr (hh x y hxy)⟩
  tfae_have 2 ↔ 4 := ⟨fun hh x y hxy => ((paired_tests red hxy).out 3 7).mp (hh x y hxy),
    fun hh x y hxy => ((paired_tests red hxy).out 3 7).mpr (hh x y hxy)⟩
  tfae_have 2 → 5 := fun hh x _ hψ =>
    (line_test red x hψ).mp (hh _ _ (value_one red x hψ))
  tfae_have 5 → 9 := fun hh => ⟨p,φ,hp,hφ,hh p φ hφ⟩
  tfae_have 9 → 1 := fun ⟨x,_,hd,hψ,hf⟩ => (dense_line_iff red x hψ hd).mp hf
  tfae_have 5 ↔ 6 := ⟨fun hh x ψ hψ =>
    (central_lie red x hψ).mp ((line_test red x hψ).mpr (hh x ψ hψ)),
    fun hh x ψ hψ => (line_test red x hψ).mp ((central_lie red x hψ).mpr (hh x ψ hψ))⟩
  tfae_have 5 ↔ 7 := ⟨fun hh x ψ hψ =>
    (central_group red x hψ).mp ((line_test red x hψ).mpr (hh x ψ hψ)),
    fun hh x ψ hψ => (line_test red x hψ).mp ((central_group red x hψ).mpr (hh x ψ hψ))⟩
  tfae_finish

end
end PhaseTwo.OrbitFieldMarkedPair
