import PhaseTwo.HeightKernelRankStage
import PhaseTwo.HeightKernelJointGood
import PhaseTwo.ABDimensionDegree

/-! # Descent of the dimension formulas for stages and quotients -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightField _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {E A : Type} [Field E] [Algebra K E] [IsAlgClosed E]
    [CommRing A] [Algebra E A] {L : AffineGroup E A} {F : L.Flag} {d : F.Data}


theorem piece_rank {P Q : Submodule K M} [Module.Finite K Q] (h : P ≤ Q) :
    Module.finrank K Q = Module.finrank K P + Module.finrank K (Piece P Q) :=
  rank_short (Submodule.inclusion_injective h) (LinearMap.exact_iff.mp (project_exact h))
    (project_onto P Q)

/-- Both rank formulas over the ground field. The finite set of labels and
the weights of the induced representations are taken over the geometric field. -/
def Counts (d : F.Data) (c : F.P → ℕ) (R : ℤ → Submodule K M) : Prop :=
  ∃ I : Finset F.P, (∀ μ, μ ∈ I ↔ 0 < c μ) ∧
    ∀ m : ℤ, Module.Finite K (R m) ∧
      Module.finrank K (R m) = cumulative d c I m ∧
      Module.finrank K (Piece (R (m-1)) (R m)) = row d c I m

omit [Algebra K E] in
theorem counts_of_rank {R : ℤ → Submodule K M} (hR : Monotone R) {c : F.P → ℕ}
    (I : Finset F.P) (hi : ∀ μ, μ ∈ I ↔ 0 < c μ)
    (hr : ∀ m : ℤ, Module.Finite K (R m) ∧ Module.finrank K (R m) = cumulative d c I m) :
    Counts d c R := by
  refine ⟨I,hi,fun m => ⟨(hr m).1,(hr m).2,?_⟩⟩
  let := (hr m).1
  apply Nat.add_left_cancel (n := Module.finrank K (R (m-1)))
  rw [← piece_rank (hR (show m-1 ≤ m by omega)),(hr m).2,(hr (m-1)).2,cumulative_step]

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra E C]
    [CharP E 2] [Algebra.FiniteType E A]

theorem counts_of_finiteGood (red : L.Reductive)
    {V : L.Representation (Untwist E C)} {S : Submodule E (Untwist E C)}
    {R : ℤ → Submodule K B} {c : F.P → ℕ} {i : B →+* C} (h : Scalar.Extends K E i)
    (hR : Monotone R) (hp : ∀ m, Untwist.sub (extendSpace h (R m)) = S ⊓ d.W V m)
    (hc : ∀ μ, multiplicity d V S μ = c μ)
    (hJ : FiniteGood d V S (L.separating_of_smooth red.smooth)) :
    Counts d c R := by
  obtain ⟨J,_,hs,n,hn⟩ := hJ
  have hS : Module.Finite E S := hn ▸ (hs n).1
  have hi := rank_filtered red J hn
  rw [funext hc] at hi
  obtain ⟨I,hi,hr⟩ := hi
  refine counts_of_rank hR I hi fun m => ?_
  have hu := hr m
  have hf : Module.Finite E ↥(S ⊓ d.W V m) := finite_intersection hS
  rw [← hp m] at hu hf
  let := ABDimension.finite_of_untwisted (extendSpace h (R m))
  let f := restrictSpace h (R m) _ rfl
  exact ⟨ABDimension.descend_finite f,
    (ABDimension.finrank_scalar f).trans ((Untwist.finrank _).symm.trans hu)⟩


end
end PhaseTwo.HeightKernel
