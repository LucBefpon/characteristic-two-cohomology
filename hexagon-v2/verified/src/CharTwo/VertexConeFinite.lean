import CharTwo.VertexSectionFinite
import CharTwo.VertexConeNormalize
import CharTwo.VertexPointCover

/-!
# Finiteness and integrality of the punctured section ring

The local rings at nonzero rational zeros of the vector field are assumed
reduced. For the lower bound on dimension it suffices to exhibit two
nonproportional zeros. Once the reduced zero locus is irreducible, the
rest of the proof of module finiteness in the sections lemma is algebraic.
-/

noncomputable section
namespace CharTwo.Vertex

open Normalize MvPolynomial
set_option autoImplicit false

variable {ι K : Type} [Field K] [CharP K 2] {D : Differential K (Poly ι K)}

theorem linearForms_in_radical (a : D.Cone) (ha : a ∈ linearForms D) :
    a ∈ Ideal.radical (R := D.Cone) (Ideal.span (Set.range (D.eval ∘ squareClass D))) := by
  let I : Ideal D.Cone := Ideal.span (Set.range (D.eval ∘ squareClass D))
  have h : linearForms D ≤ (Ideal.radical (R := D.Cone) I).restrictScalars K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨2,?_⟩
    rw [← map_pow]
    exact Ideal.subset_span ⟨i,rfl⟩
  exact h ha

variable [DecidableEq ι]

/-- Reduced principal opens give a reduced ring of sections. -/
theorem puncture_reduced (hr : ∀ i : ι, IsReduced (Local D {i})) :
    IsReduced ↥(Puncture D) := by
  constructor
  intro x hx
  apply Subtype.ext
  funext i
  have := hr i
  obtain ⟨n,hn⟩ := hx
  exact IsNilpotent.eq_zero (x := x.val i) ⟨n,congrArg (fun t : Puncture D => t.val i) hn⟩

variable [Fintype ι] [IsAlgClosed K] [IsDomain D.Cone]

theorem sections_finite [IsReduced ↥(Puncture D)] (h : Quadratic D) (hd : TwoDirections D) :
    Module.Finite D.H ↥(Puncture D) ∧ IsDomain ↥(Puncture D) := by
  let := D.cohomology_finiteType
  let := Algebra.FiniteType.isNoetherianRing K D.H
  obtain ⟨σ,hσ,hn,w,hw⟩ := normalize_cone h hd
  exact finite_sections (R := D.H) (A := D.Cone) (squareClass D) D.eval D.eval_finite
    (fun a => (D.eval_eq_zero_iff a).mp) hw (fun i => linearForms_in_radical _ (hw.1 i))

theorem sections_of_local (h : Quadratic D) (hd : TwoDirections D)
    (hl : ∀ (x : ι → K) (hx : ZeroOf D x), x ≠ 0 → IsReduced (PointLocal hx)) :
    Module.Finite D.H ↥(Puncture D) ∧ IsDomain ↥(Puncture D) := by
  let := puncture_reduced (reduced_charts_of_points hl)
  exact sections_finite h hd

end CharTwo.Vertex
