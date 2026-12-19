import CharTwo.FamilyCocycle
import CharTwo.FamilyFinite
import CharTwo.FamilyChangeExact
import CharTwo.FamilyFree
import CharTwo.FamilySpecialization
import CharTwo.FamilyAway

/-!
# Base change for the relative comparison on an actual group

The operator is defined on the extended adic Rees algebra of the
identity. Its homology map is the coefficientwise restriction to Tate
classes. All freeness and separation premises are discharged over the
original field. The parameter algebra may be nonreduced or nonflat.
-/
namespace CharTwo.AffineGroup
noncomputable section
open Family Symbol Frontier.Tate
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]

variable (G : AffineGroup K A)

abbrev adicRees := Rees K (adic G.m)
abbrev tateRees := Rees K G.F

def relativeComplex : Periodic (Polynomial K) G.adicRees Polynomial.X :=
  letI := G.coordinate_char
  G.inversionTangent.periodic K

theorem relative_coeff (x : G.adicRees) (i : ℤ) :
    (G.relativeComplex.d x).val.coeff i = x.val.coeff (i+1) + G.σ (x.val.coeff (i+1)) := by
  let := G.coordinate_char
  exact G.inversionTangent.operator_coeff K x i

def cycleCoefficient (z : G.relativeComplex.cycles) (i : ℤ) : fixedRing G.σ.toRingHom :=
  letI := G.coordinate_char
  G.inversionTangent.fixedCoeff K z i

theorem cycleCoefficient_val (z : G.relativeComplex.cycles) (i : ℤ) :
    (G.cycleCoefficient z i).val = z.val.val.coeff i := rfl

variable {G} [Algebra.FiniteType K A]

namespace Reductive
variable (h : G.Reductive)

def relativeComparison : G.relativeComplex.H ≃ₐ[Polynomial K] G.tateRees :=
  letI := G.coordinate_char
  h.adicSymbols.relative

theorem relativeComparison_class (z : G.relativeComplex.cycles) (i : ℤ) :
    (h.relativeComparison (G.relativeComplex.cls z)).val.coeff i =
      Symbol.cls G.σ.toRingHom (G.cycleCoefficient z i) := by
  let := G.coordinate_char
  exact h.adicSymbols.relative_coeff z i

include h in
theorem adic_free : Module.Free (Polynomial K) G.adicRees := by
  let := h.domain
  let := Algebra.FiniteType.isNoetherianRing K A
  have hn : G.m ≠ ⊤ := fun he => one_ne_zero
    ((G.ε.map_one).symm.trans ((G.mem_m _).mp (G.m.eq_top_iff_one.mp he)))
  exact free_rees K (adic G.m) (fun _ hx => CharTwo.adic_separated G.m hn hx)

include h in
theorem tate_free : Module.Free (Polynomial K) G.tateRees := by
  have a := (theoremAFields K).at_group G h
  let := a.tate_ring.finite
  apply free_rees
  intro x hx
  have he := Ideal.mem_iInf.mpr (show ∀ i, x ∈ G.F i from hx)
  rwa [a.separated,Submodule.mem_bot] at he

include h in
theorem homology_free : Module.Free (Polynomial K) G.relativeComplex.H := by
  let := h.tate_free
  exact Module.Free.of_equiv h.relativeComparison.symm.toLinearEquiv

include h in
theorem arbitrary_base_change (C : Type*) [CommRing C] [Algebra (Polynomial K) C] :
    Function.Bijective (G.relativeComplex.canonical C) := by
  let := h.adic_free
  let := h.homology_free
  exact G.relativeComplex.base_bijective C

def relativeAfter (C : Type*) [CommRing C] [Algebra (Polynomial K) C] :
    C ⊗[Polynomial K] G.relativeComplex.H ≃ₐ[C] (G.relativeComplex.change C).H :=
  AlgEquiv.ofBijective _ (h.arbitrary_base_change C)

end Reductive
end
end CharTwo.AffineGroup
