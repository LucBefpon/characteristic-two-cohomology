import CharTwo.SymbolSLRoots

/-!
# The indexing and the representation-theoretic consequences for SL₂

The dominant self-dual monoid is ℕ, with q representing qω. Both
height and internal degree are q. The character formula has one
costandard summand in each degree, and both canonical shifts are two.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open AffineGroup
variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] {F : (group K).Flag} (d : F.Data)

theorem degree_multiple (q : ℕ) : d.degree (q • ω d) = q := by
  induction q with
  | zero => rw [zero_smul,d.degree_zero,Nat.cast_zero]
  | succ q ih => rw [succ_nsmul,d.degree_add,ih,degree_ω,Nat.cast_succ]

def index : ℕ ≃+ ↥d.Λ where
  toFun q := ⟨q • ω d,(dominant d _).mpr (by rw [degree_multiple];exact Int.natCast_nonneg _)⟩
  invFun x := (d.degree x.val).toNat
  map_add' q r := Subtype.ext (add_nsmul (ω d) q r)
  left_inv q := by
    change (d.degree (q • ω d)).toNat = q
    rw [degree_multiple,Int.toNat_natCast]
  right_inv x := by
    apply Subtype.ext
    apply degree_injective d
    change d.degree ((d.degree x.val).toNat • ω d) = d.degree x.val
    rw [degree_multiple,Int.toNat_of_nonneg (d.degree_nonneg x)]

theorem index_val (q : ℕ) : (index d q).val = q • ω d := rfl

theorem index_height (q : ℕ) : d.height (index d q).val = q :=
  (height d _).trans (degree_multiple d q)

theorem row (q : ℕ) (x : d.Λ) : d.degree x.val = q ↔ x = index d q :=
  ⟨fun h => Subtype.ext (degree_injective d (h.trans (degree_multiple d q).symm)),
    by rintro rfl;exact degree_multiple d q⟩

/-- The weight multiplicity in cohomological degree q is that of the
single induced representation of highest weight qω. -/
theorem character_formula (q : ℕ) (μ : F.P) :
    Module.finrank K (d.extWeightSpace (reductive K) q μ) = Module.finrank K
      (d.schemeWeight (Induced.rep ((group K).separating_of_smooth (reductive K).smooth)
        d.weights (q • ω d)) μ) := by
  obtain ⟨L,hL,hμ⟩ := (d.weights_and_degrees (reductive K)).character.formula q
  have he : L = {index d q} := by
    ext x
    rw [hL,row,Finset.mem_singleton]
  rw [hμ,he,Finset.sum_singleton,index_val]

include d in
theorem dimensions :
    ringKrullDim (group K).T = 2 ∧ ringKrullDim (group K).FirstExt = 2 := by
  have r := d.weights_and_degrees (reductive K)
  rw [r.tate_dimension,r.ext_dimension,D_eq d]
  norm_num

include d in
theorem canonical :
    (group K).cupAction_graded.ModuleShift (group K).cupInternal 2 2 ∧
    (group K).extAction_graded.ModuleShift (group K).extInternal 2 2 := by
  have h := (gradedConsequences.all_flags K (group K) (reductive K) F d).2
  rwa [D_eq d] at h

end
end CharTwo.SL2
