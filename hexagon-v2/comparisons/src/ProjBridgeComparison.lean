import ProjBridgeMatch
import Char2AtlasGlobalSections

/-! Comparison of the full section algebra with the atlas coefficient ring,
including an equality at every coefficient of any inhomogeneous sum. -/
noncomputable section
namespace ProjBridge.Presentation
open Char2Atlas CharTwo.Vertex.FRegular Polynomial
open scoped DirectSum
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [PreirreducibleSpace Y] {P : GivenSheaf K E Y} {D : LineBundleCover P.stalks ι}
    {M : CartierData P.stalks} {r : ι → E} (h : D.Presentation M r) (y : Y) {n m : ℕ}

def term (n : ℕ) : Global D n →ₗ[K] M.sectionRing where
  toFun s := ⟨monomial n (coeff h y n s).val, CartierData.monomial_mem.mpr (coeff h y n s).property⟩
  map_add' s t := by
    apply Subtype.ext
    change monomial n (coeff h y n (s+t)).val = _ + _
    rw [map_add, Submodule.coe_add, map_add]
  map_smul' k s := by
    apply Subtype.ext
    change monomial n (coeff h y n (k • s)).val = k • monomial n (coeff h y n s).val
    rw [map_smul, Submodule.coe_smul_of_tower, smul_monomial]

theorem term_unit : term h y 0 (Power.unit D ⊤) = 1 := by
  apply Subtype.ext
  change monomial 0 (coeff h y 0 (Power.unit D ⊤)).val = 1
  rw [coeff_unit, monomial_zero_one]

theorem term_mul (s : Global D n) (t : Global D m) :
    term h y (n + m) (Power.mul s t) = term h y n s * term h y m t := by
  apply Subtype.ext
  change monomial _ (coeff h y (n+m) (Power.mul s t)).val =
    monomial n (coeff h y n s).val * monomial m (coeff h y m t).val
  rw [coeff_mul, monomial_mul_monomial]

def compare : SectionAlgebra D →ₐ[K] M.sectionRing :=
  DirectSum.toAlgebra K (Global D) (term h y) (term_unit h y) (term_mul h y)

theorem compare_of (s : Global D n) :
    compare h y (DirectSum.of (Global D) n s) = term h y n s :=
  DirectSum.toModule_lof K n s

theorem compare_coeff (z : SectionAlgebra D) (n : ℕ) :
    (compare h y z).val.coeff n = (coeff h y n (z n)).val := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, map_zero]; exact coeff_zero n
  | add u v hu hv =>
    rw [map_add, Subalgebra.coe_add, Polynomial.coeff_add, hu, hv,
      DirectSum.add_apply, map_add, Submodule.coe_add]
  | of i s =>
    rw [compare_of]
    change (monomial i (coeff h y i s).val).coeff n =
      (coeff h y n (DirectSum.component K ℕ (Global D) n (DirectSum.lof K ℕ (Global D) i s))).val
    rw [DirectSum.component.of, coeff_monomial_apply]
    by_cases e : i = n
    · subst i
      simp
    · rw [ite_eq_right e, dite_eq_right e, map_zero]; rfl

theorem bijective : Function.Bijective (compare h y) := by
  constructor
  · intro z w e
    apply DirectSum.ext
    intro n
    apply (coeff h y n).injective
    exact Subtype.ext (by rw [← compare_coeff, ← compare_coeff, e])
  · intro p
    let s (n : ℕ) := (coeff h y n).symm ⟨p.val.coeff n, p.property n⟩
    refine ⟨∑ n ∈ p.val.support, DirectSum.of (Global D) n (s n), ?_⟩
    apply Subtype.ext
    change M.sectionRing.val (compare h y _) = _
    rw [map_sum, map_sum]
    refine (Finset.sum_congr rfl fun n _ => ?_).trans p.val.sum_monomial_eq
    rw [compare_of]
    change monomial n (coeff h y n ((coeff h y n).symm _)).val = _
    rw [LinearEquiv.apply_symm_apply]

def equivalence : SectionAlgebra D ≃ₐ[K] M.sectionRing :=
  AlgEquiv.ofBijective (compare h y) (bijective h y)

theorem equivalence_coeff (z : SectionAlgebra D) (n : ℕ) :
    (equivalence h y z).val.coeff n = (coeff h y n (z n)).val := compare_coeff h y z n

include h y in
theorem strong (g : GlobalSections P.stalks) : Strong (SectionAlgebra D) :=
  Strong.of_equiv (equivalence h y).toRingEquiv (g.graded M)

end ProjBridge.Presentation
end
