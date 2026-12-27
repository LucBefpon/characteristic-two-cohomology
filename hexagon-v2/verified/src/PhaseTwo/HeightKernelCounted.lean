import PhaseTwo.HeightKernelRankLayer

/-! # Every good filtration of the joint stage and its quotient has the prescribed labels -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
    {V : L.Representation M} {Z : L.Representation N}
    {P Q S T U : Submodule K M} {α μ : F.P} {m : ℤ} {x y : M}


/-- Every exhaustive good filtration reaches the stated submodule at a finite
index and gives the same count for every label. -/
def Realizes (d : F.Data) (V : L.Representation M) (S : Submodule K M) (c : F.P → ℕ) : Prop :=
  ∀ J : GoodFiltrationSub d V S, (∃ n, J.stage n = S) ∧
    ∀ n : ℕ, J.stage n = S → ∀ μ, factorCount J μ n = c μ

variable [CharP K 2] [Algebra.FiniteType K A]

theorem realizes [Module.Finite K S] (red : L.Reductive) {c : F.P → ℕ}
    (h : ∀ μ, multiplicity d V S μ = c μ) : Realizes d V S c := by
  intro J
  obtain ⟨n,hn⟩ := common_stage J (le_refl S)
  exact ⟨⟨n,le_antisymm (J.le _) hn⟩,fun i hi μ => (count_factors red J μ hi).trans (h μ)⟩

/-- The counts refer to any rational realization of the two subquotients.
Existence of one such realization, with strict rational filtrations, is part
of the conclusion via `toGoodAt`. -/
structure CountedAt (red : L.Reductive) (d : F.Data) (V : L.Representation M)
    (P Q : Submodule K M) (m : ℤ) (c : F.P → ℕ) : Prop extends GoodAt red d V P Q m where
  finite : Module.Finite K Q
  stage_count : Realizes d V Q (fun μ => if d.height μ ≤ m then c μ else 0)
  layer_count : ∀ (X : L.Representation Q) (Y : L.Representation (Piece P Q)),
    X.TestMap V Q.subtype → X.TestMap Y (project P Q) →
    Realizes d Y ⊤ (fun μ => if d.height μ = m then c μ else 0)

theorem counted_at (red : L.Reductive) {c : F.P → ℕ}
    (hp : P = S ⊓ d.W V (m-1)) (hq : Q = S ⊓ d.W V m)
    (hc : ∀ μ, multiplicity d V S μ = c μ)
    (h : FiniteGood d V S (L.separating_of_smooth red.smooth)) :
    CountedAt red d V P Q m c := by
  have h' := h
  obtain ⟨J,_,hs,n,hn⟩ := h'
  have ht : Module.Finite K S := hn ▸ (hs n).1
  have hf : Module.Finite K Q := by rw [hq]; exact finite_intersection ht
  refine ⟨at_level red J m hp hq,hf,realizes red (fun μ => ?_),fun X Y hi he => ?_⟩
  · rw [hq,stage_multiplicity,hc]
  apply realizes red
  intro μ
  rw [layer_multiplicity red h hp hq hi he,hc]


end
end PhaseTwo.HeightKernel
