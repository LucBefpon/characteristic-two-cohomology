import CharTwo.HeightSquares

/-! # Rank transfer from the two-sided and puncture calculations -/
namespace CharTwo.AffineGroup.Flag.Data
open Symbol
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B]
  [Algebra K B] [IsAlgClosed K] [IsReduced A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {X : G.AlgebraAction (Untwist K B)} {f : Untwist K B →ₐ[K] A}

namespace Peaks
variable (p : d.Peaks X (G.ε.comp f))

theorem lower_of_layers (fin : d.FiniteSections) (inj : Function.Injective f)
    (act : ∀ g x, f (X.act g x) = G.regularL g (f x))
    (s : d.boundedWeights.Split G.regularL)
    (layers : ∀ n : ℕ, ∃ U : Submodule K B,
      (∀ b ∈ U, f (Untwist.of K B b) ^ 2 ∈ s.level (heightCut n)) ∧
      Module.finrank K U = ∑ m ∈ Finset.range n, ∑ i,
        Module.finrank K (G.Induced d.boundedWeights (p.expansion.doubled.half m i))) :
    p.LowerBound := by
  intro m
  by_cases hneg : m < 0
  · rw [Expansion.size, p.expansion.upto_neg hneg, Finset.sum_empty]
    exact Nat.zero_le _
  let n := m.toNat+1
  obtain ⟨U,hu,he⟩ := layers n
  have hn : (n:ℤ)-1 = m := by unfold n; omega
  have hh : heightCut n = 2*m := by unfold heightCut; omega
  have hle : Untwist.sub U ≤ d.W X.rep m := by
    intro x hx
    rw [mem_W_iff_regular inj act]
    apply d.level_root s
    rw [← hh]
    exact hu (Untwist.val x) hx
  let := (p.estimate fin m).1
  let := Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  rw [← p.expansion.size_eq, hn] at he
  rw [← he, ← Untwist.finrank U]
  exact Submodule.finrank_mono hle

end Peaks
end
end CharTwo.AffineGroup.Flag.Data
