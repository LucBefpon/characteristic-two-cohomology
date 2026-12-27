import PhaseTwo.YonedaScalarAction
import PhaseTwo.YonedaScalarFinite

/-! # Compatibility with the integer recording extension length -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_first finite_dist finiteAug

local notation "E" => G.extendField L
local notation "ε" => G.aug
local notation "θ" => AffineGroup.aug (G.extendField L)
local notation "F" => G.scalarDist L
local notation "κ" => G.barChange_semilinear L
local notation "B" => AffineGroup.Dist (G.extendField L)
variable {n : ℕ}

def component (q : ℕ) : Module.End K G.SmallYoneda :=
  G.smallYonedaDerived.symm.toLinearMap.comp
    ((G.extComponent q).comp G.smallYonedaDerived.toLinearMap)

theorem component_derived (q : ℕ) (z : G.SmallYoneda) :
    G.smallYonedaDerived (component G q z) = G.extComponent q (G.smallYonedaDerived z) :=
  G.smallYonedaDerived.apply_symm_apply _

theorem component_mem (q : ℕ) (z : G.SmallYoneda) : component G q z ∈ G.smallYonedaGrade q := by
  rw [← G.smallYonedaDerived_degree,component_derived]
  obtain ⟨x,hx⟩ := G.barExt.surjective (G.smallYonedaDerived z)
  rw [← hx,G.extComponent_bar,G.barExt_mem_iff]
  exact Bar.component_mem _ _ _ _

theorem component_same (q : ℕ) (z : G.SmallYoneda) (hz : z ∈ G.smallYonedaGrade q) :
    component G q z = z := by
  apply G.smallYonedaDerived.injective
  rw [component_derived]
  rw [← G.smallYonedaDerived_degree] at hz
  obtain ⟨x,hx⟩ := G.barExt.surjective (G.smallYonedaDerived z)
  rw [← hx,G.barExt_mem_iff] at hz
  rw [← hx,G.extComponent_bar,Bar.component_same hz]

variable (L)

theorem scalar_component (q : ℕ) (z : G.SmallYoneda) :
    component (G.extendField L) q (scalar G L z) = scalar G L (component G q z) := by
  apply (G.extendField L).smallYonedaDerived.injective
  rw [component_derived,scalar_derived,G.scalarExt_component,scalar_derived,component_derived]

theorem scalar_degree (q : ℕ) (z : G.SmallYoneda) :
    scalar G L z ∈ (G.extendField L).smallYonedaGrade q ↔ z ∈ G.smallYonedaGrade q := by
  constructor
  · intro h
    have a := component_same (G.extendField L) q _ h
    rw [scalar_component] at a
    exact (scalar_extends G L).injective a ▸ component_mem G q z
  intro h
  rw [← component_same G q z h,← scalar_component]
  exact component_mem _ _ _

theorem extend_degree (q : ℕ) :
    ((G.smallYonedaGrade q).baseChange L).map (extend G L).toLinearMap =
      (G.extendField L).smallYonedaGrade q :=
  (scalar_extends G L).grade_projection _ _ _ _ (scalar_component G L q)
    (component_mem G q) (component_same (G.extendField L) q)
    (fun x => (scalar_degree G L q x).mpr)

theorem same_iff {x x' : G.FiniteSequence n}
    {y y' : (G.extendField L).FiniteSequence n}
    (c : BaseChange G x.toAll y.toAll) (c' : BaseChange G x'.toAll y'.toAll) :
    (∃ z, y.Step z ∧ y'.Step z) ↔ ∃ z, x.Step z ∧ x'.Step z := by
  rw [← G.sequenceClass_equal,← (G.extendField L).sequenceClass_equal,
    ← scalar_sequence G L c,← scalar_sequence G L c']
  exact (scalar_extends G L).injective.eq_iff

end
end PhaseTwo.YonedaScalar
