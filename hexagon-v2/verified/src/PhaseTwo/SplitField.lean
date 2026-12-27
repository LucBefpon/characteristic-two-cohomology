import PhaseTwo.SplitFieldChart
import Mathlib.FieldTheory.IsSepClosed

/-!
# Finite Galois splitting, including imperfect fields

A split maximal torus is constructed as an actual group-scheme map with
a compatible geometric flag. Over a separably closed field the chart
is obtained directly over the field itself.
-/
namespace PhaseTwo.SplitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice PhaseTwo.SeparablePoint
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
open UpperField
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
variable {G : AffineGroup K A}
variable [Algebra.FiniteType K A] [CharP K 2] [CharP L 2] [IsAlgClosed L]

omit [CharP K 2] in
theorem marked_iff (red : G.Reductive) : Marked G L ↔
    ∃ (r : ℕ) (σ : (splitTorus K r).Hom G), SplitMaximal L σ := by
  refine ⟨fun h => h.split,?_⟩
  rintro ⟨r,σ,hs⟩
  exact ⟨hs.flag red,σ,hs.chart red⟩

variable [Algebra.IsAlgebraic K L]

theorem separably_closed [IsSepClosed K] (red : G.Reductive) : Marked G L := by
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
  obtain ⟨P,hP⟩ := separable (L := L) red S
  rw [IntermediateField.eq_bot_of_isSepClosed_of_isSeparable (separableClosure K L)] at hP
  exact ⟨P,chart_of_realized (realize_all hS fun a ha =>
    realize (hP a ha) fun _ hx => IntermediateField.mem_bot.mp hx)⟩

theorem eventually_split (red : G.Reductive) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧
      ∀ D : IntermediateField K L, E ≤ D → Marked (G.extendField D) L := by
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
  obtain ⟨E,hf,hg,P,hP⟩ := finite_chart (L := L) red S
  refine ⟨E,hf,hg,fun D hD => ?_⟩
  have h (a : A) : Realized D P a :=
    realize_all hS (fun a ha => realize (hP a ha) (fun x hx => ⟨⟨x,hD hx⟩,rfl⟩)) a
  exact ⟨(G.towerIso D L).moveFlag P,chart_of_realized (realize_tower h)⟩

theorem exists_galois (red : G.Reductive) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧
      Marked (G.extendField E) L := by
  obtain ⟨E,hf,hg,hs⟩ := eventually_split (L := L) red
  exact ⟨E,hf,hg,hs E le_rfl⟩

theorem split_galois (red : G.Reductive) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧
      ∃ (r : ℕ) (σ : (splitTorus E r).Hom (G.extendField E)), SplitMaximal L σ := by
  obtain ⟨E,hf,hg,hs⟩ := exists_galois (L := L) red
  exact ⟨E,hf,hg,hs.split⟩

end
end PhaseTwo.SplitField
