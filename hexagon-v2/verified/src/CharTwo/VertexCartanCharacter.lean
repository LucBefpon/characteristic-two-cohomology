import CharTwo.VertexCartanJoint
import CharTwo.VertexCupFinite

/-!
# The coefficientwise character assertion from the height comparison

The cohomological comparison and the cascade expansion imply every
clause of the character assertion in Theorem B. Even finiteness of
the spaces of sections follows here from the normalized bar complex.
-/

noncomputable section
namespace CharTwo.AffineGroup

open Vertex
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {s : G.Smooth}

omit [IsAlgClosed K] in
theorem untwistGrading_nat (G : AffineGroup K A) (q : ℕ) :
    G.untwistGrading.part q = Untwist.sub (G.Hq q) := by
  ext x
  rw [Regular.Grading.mem_part]
  change x ∈ Untwist.sub (G.cupDegree q) ↔ _
  rw [G.cupDegree_nat]

theorem untwistGrading_stable (s : G.Smooth) (q : ℤ)
    (g : G.Point K) (y : Untwist K G.H) (hy : y ∈ G.untwistGrading.part q) :
    (G.cupUntwist s).rep.onPoints g y ∈ G.untwistGrading.part q := by
  rw [AlgebraAction.act_rep]
  unfold cupUntwist
  rw [AlgebraAction.untwist_act]
  exact G.cupAction_graded g q _ hy

namespace Flag.Data.CohomologicalComparison

variable (hc : d.CohomologicalComparison s)
include hc

theorem finite_sections (i : d.Λ) : Module.Finite K (d.nabla i.val) := by
  obtain ⟨E⟩ := hc.associated
  let B := E.split d.cartanDegreeGrading G.untwistGrading
  let n := (d.degree i.val).toNat
  let := cup_untwist_finite G n
  have hmem (x : d.cartanFamily.space i) :
      B.lift (d.cartanFamily.incl i x) ∈ Untwist.sub (G.Hq n) := by
    rw [← G.untwistGrading_nat,Regular.Grading.mem_part]
    apply (B.graded _ _).mpr
    rw [show (n : ℤ) = d.degree i.val from Int.toNat_of_nonneg (d.degree_nonneg i)]
    exact d.incl_degree i x
  let f := (B.lift.toLinearMap.comp (d.cartanFamily.incl i)).codRestrict _ hmem
  suffices h : Function.Injective f from Module.Finite.of_injective f h
  intro x y h
  have hh := congrArg (fun z : Untwist.sub (G.Hq n) => z.val) h
  have he : d.cartanFamily.incl i x = d.cartanFamily.incl i y := B.lift.injective hh
  simpa only [IndexedAlgebra.component_incl] using congrArg (d.cartanFamily.component i) he

theorem weight_equiv (q : ℕ) (μ : F.P) :
    Nonempty (d.joint q μ ≃ₗ[K]
      ↥(Untwist.sub (G.Hq q) ⊓ d.weight (G.cupUntwist s).rep μ : Submodule K _)) := by
  obtain ⟨e,he⟩ := hc
  let E := e.associated G.untwistGrading (fun n z => by rw [G.untwistGrading_nat];exact he n z)
  rw [← G.untwistGrading_nat]
  exact ⟨e.jointEquiv G.untwistGrading E rfl q μ
      (fun g _ => untwistGrading_stable s q g)⟩

theorem character (h : d.Expansion) : d.CharacterFormula s where
  nonnegative := d.degree_nonneg
  finite_sections := hc.finite_sections
  finite_degree := cup_untwist_finite G
  formula q := by
    refine ⟨h.degrees q,fun _ => h.mem_degrees,fun μ => ?_⟩
    obtain ⟨E⟩ := hc.weight_equiv q μ
    exact E.finrank_eq.symm.trans (h.joint_rank q μ hc.finite_sections)

end Flag.Data.CohomologicalComparison
end CharTwo.AffineGroup
