import PhaseTwo.OrbitFieldChainDisplay
import PhaseTwo.KernelFieldStabilizer
import CharTwo.ScalarQuotient
import PhaseTwo.OrbitFieldChainEqualizer
import PhaseTwo.OrbitFieldChainSubgroup
import PhaseTwo.OrbitFieldSplitReduced

/-! # Right invariants of the reduced subgroup scheme and its relative Frobenius image -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit


/-- The closure presentation leaves even the full fibre unchanged. -/
theorem closure_stabilizer (X : G.AlgebraAction B) (p : B →ₐ[K] K) :
    ((OrbitField.action X p).schemeStabilizer (Orbit.point X p)).ideal =
      (X.schemeStabilizer p).ideal := by
  apply congrArg (Ideal.span : Set A → Ideal A)
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨c,rfl⟩ := res_surj X p b
    exact ⟨c,congrArg (· - algebraMap K A (p c)) (pull_res X p c).symm⟩
  rintro ⟨c,rfl⟩
  exact ⟨res X p c,congrArg (· - algebraMap K A (p c)) (pull_res X p c)⟩

def Geometric (X : G.AlgebraAction B) (p : B →ₐ[K] K) : Prop :=
  IsReduced (AlgebraicClosure K ⊗[K] (A ⧸ (X.schemeStabilizer p).ideal.radical))

variable [CharP K 2]

theorem geometric_of_perfect [PerfectField K] (X : G.AlgebraAction B) (p : B →ₐ[K] K) :
    Geometric X p := by
  let := reduced_quotient (X.schemeStabilizer p).ideal
  exact (OrbitFieldSplit.square_independent K (AlgebraicClosure K)).tensor _

variable [Algebra.FiniteType K A] {X : G.AlgebraAction B} {p : B →ₐ[K] K}

omit [CharP K 2] in
theorem geometric_extends (hg : Geometric X p)
    (L : Type) [Field L] [Algebra K L] {C : Type} [CommRing C] [Algebra L C]
    {j : B →+* C} (w : Scalar.Extends K L j) {Y : (G.extendField L).AlgebraAction C}
    (hw : FieldTest.Compatible w X Y) {q : C →ₐ[L] L}
    (hp : ∀ b, q (j b) = algebraMap K L (p b)) :
    (X.schemeStabilizer p).ideal.radical.map (Scalar.incl K L A) =
      (Y.schemeStabilizer q).ideal.radical := by
  let := CharTwo.Geometric.reduced_tensor (R := L) hg
  rw [← KernelField.stabilizer_ideal w hw hp]
  exact (Scalar.Extends.original K L A).map_radical _

variable (h : Display X p)
include h

theorem Display.relative_eq (hg : Geometric X p) : invariant X p = relative (redRight X p) :=
  h.reduced.trans (right_equalizer h.smooth _ hg)

theorem Display.chain (hg : Geometric X p) :
    ∃ J : G.SubgroupEquations,
      RingHom.ker J.incl.pull.toRingHom = (X.schemeStabilizer p).ideal.radical ∧
      (∀ a, a ∈ redRight X p ↔ J.incl.RightFixed a) ∧
      relative (image X p) ≤ invariant X p ∧
      invariant X p = relative (redRight X p) ∧
      invariant X p ≤ image X p ∧
      image X p ≤ redRight X p :=
  ⟨reduction _ hg,reduction_kernel _ hg,reduction_fixed _ hg,h.coordinates,h.relative_eq hg,
    h.restriction,h.right.trans h.right_red⟩

theorem Display.perfect [PerfectField K] :
    ∃ J : G.SubgroupEquations,
      RingHom.ker J.incl.pull.toRingHom = (X.schemeStabilizer p).ideal.radical ∧
      (∀ a, a ∈ redRight X p ↔ J.incl.RightFixed a) ∧
      squareSet (image X p) ⊆ (invariant X p : Set A) ∧
      (invariant X p : Set A) = squareSet (redRight X p) ∧
      invariant X p ≤ image X p ∧
      image X p ≤ redRight X p := by
  obtain ⟨J,hJ,hf,hl,he,hr,hi⟩ := h.chain (geometric_of_perfect X p)
  refine ⟨J,hJ,hf,?_,?_,hr,hi⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact hl (square_mem ha)
  rw [he]
  exact relative_perfect (fun _ => PerfectRing.bijective_frobenius.surjective _) _

end
end PhaseTwo.OrbitFieldChain
