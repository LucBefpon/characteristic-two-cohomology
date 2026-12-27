import PhaseTwo.LayerChartWitness

/-! # Simultaneous comparison of every choice of the three rational filtrations -/

namespace PhaseTwo.LayerChart
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic LayerSplit
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open FrobeniusAction GaloisLayer
variable {K E A M N L : Type} [Field K] [Field E] [CharP K 2] [CharP E 2] [Algebra K E]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing M] [Algebra K M]
    [CommRing N] [Algebra K N] {H : AffineGroup K A} {redH : H.Reductive}
    [Field L] [Algebra E L] [IsAlgClosed L]
    {F : ((H.extendField E).extendField L).Flag} {d : F.Data}
    {V : H.frobeniusTwist.AlgebraAction M} {W : H.frobeniusTwist.AlgebraAction N}
    {D I : ℕ → Submodule K M} {J : ℕ → Submodule K N}
    {R : ℕ → ℤ → Submodule K M} {T : ℕ → ℤ → Submodule K N}
    {f : M →ₗ[K] N} {c n t : ℕ → F.P → ℕ}
    {h : ∀ q m, (R q m).map f = T q m}
variable {E' : Type} [Field E'] [CharP E' 2] [Algebra K E'] [Algebra E' L]
    [Algebra K L] [IsScalarTower K E L] [IsScalarTower K E' L]
    [CharP L 2] [Normal K E] [Normal K E'] [Normal K L]
    {F' : ((H.extendField E').extendField L).Flag} {d' : F'.Data}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    {ρ' : (splitTorus E' F'.rank).Hom (H.extendField E').frobeniusTwist}
    (hs : UpperField.Matches F ρ) (hs' : UpperField.Matches F' ρ')
    {c' n' t' : ℕ → F'.P → ℕ}
    (p : Witness redH d V W D I J h c n t) (p' : Witness redH d' V W D I J h c' n' t')

include hs hs'

theorem systems :
    Nonempty (Reindex p.src p'.src) ∧ Nonempty (Reindex p.ker p'.ker) ∧
      Nonempty (Reindex p.tgt p'.tgt) ∧
    ∀ q μ,
      c q (CartanStar.compareWeights redH F F' μ) = c' q μ ∧
      n q (CartanStar.compareWeights redH F F' μ) = n' q μ ∧
      t q (CartanStar.compareWeights redH F F' μ) = t' q μ := by
  obtain ⟨s,hs₁⟩ := levels redH hs hs' p.displays_source p'.displays_source
  obtain ⟨k,hs₂⟩ := levels redH hs hs' p.displays_kernel p'.displays_kernel
  obtain ⟨y,hs₃⟩ := levels redH hs hs' p.displays_target p'.displays_target
  exact ⟨s,k,y,fun q μ => ⟨hs₁ q μ,hs₂ q μ,hs₃ q μ⟩⟩

theorem counts (u : Joint redH d V W D I J h c n t)
    (u' : Joint redH d' V W D I J h c' n' t') (q : ℕ) (μ : F'.P) :
    c q (CartanStar.compareWeights redH F F' μ) = c' q μ ∧
    n q (CartanStar.compareWeights redH F F' μ) = n' q μ ∧
    t q (CartanStar.compareWeights redH F F' μ) = t' q μ :=
  (systems hs hs' (joint_iff.mp u).some (joint_iff.mp u').some).2.2.2 q μ
end
end PhaseTwo.LayerChart
