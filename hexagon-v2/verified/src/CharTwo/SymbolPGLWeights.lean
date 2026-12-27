import CharTwo.SymbolPGLRoots

/-! # The primitive positive root and the degree-two indexing of Theorem B -/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup
attribute [local instance] finite_type
variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] {F : (group K).Flag} (d : F.Data)

theorem degree_multiple (q : ℕ) : d.degree (q • α d) = 2 * (q : ℤ) := by
  induction q with
  | zero => rw [zero_smul,d.degree_zero,Nat.cast_zero,mul_zero]
  | succ q ih => rw [succ_nsmul,d.degree_add,ih,degree_α,Nat.cast_succ,mul_add,mul_one]

/-- q denotes q times the positive root, in degree 2q. -/
def index : ℕ ≃+ ↥d.Λ where
  toFun q := ⟨q • α d,d.Λ.nsmul_mem (α_mem d) q⟩
  invFun i := (d.degree i.val).toNat / 2
  map_add' q r := Subtype.ext (add_nsmul (α d) q r)
  left_inv q := by
    change (d.degree (q • α d)).toNat / 2 = q
    rw [degree_multiple]
    omega
  right_inv i := by
    apply Subtype.ext
    apply degree_injective d
    change d.degree (((d.degree i.val).toNat / 2 : ℕ) • α d) = d.degree i.val
    rw [degree_multiple]
    obtain ⟨m,hm⟩ := even_degree K d i
    have hn := d.degree_nonneg i
    omega

theorem index_val (q : ℕ) : (index d q).val = q • α d := rfl

theorem index_degree (q : ℕ) : d.degree (index d q).val = 2 * (q : ℤ) := degree_multiple d q

theorem index_height (q : ℕ) : d.height (index d q).val = 2 * (q : ℤ) :=
  (height d _).trans (degree_multiple d q)

/-- The positive root generates the actual character lattice. -/
theorem primitive (x : F.P) : ∃ m : ℤ, x = m • α d := by
  have pos (y : F.P) (hy : 0 ≤ d.degree y) : ∃ m : ℤ, y = m • α d := by
    obtain ⟨q,hq⟩ := (index d).surjective ⟨y,(dominant d y).mpr hy⟩
    refine ⟨q,?_⟩
    rw [Nat.cast_smul_eq_nsmul]
    exact (congrArg Subtype.val hq).symm
  rcases le_total 0 (d.degree x) with h|h
  · exact pos _ h
  have h' := d.degree_add x (-x)
  rw [add_neg_cancel,d.degree_zero] at h'
  obtain ⟨m,hm⟩ := pos (-x) (by omega)
  exact ⟨-m,by rw [neg_smul,←hm,neg_neg]⟩

theorem row (q : ℕ) (i : d.Λ) : d.degree i.val = (↑(2*q) : ℤ) ↔ i = index d q := by
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact ⟨fun h => Subtype.ext (degree_injective d (h.trans (index_degree d q).symm)),
    by rintro rfl;exact index_degree d q⟩

theorem no_odd_row (q : ℕ) (i : d.Λ) : d.degree i.val ≠ (↑(2*q+1) : ℤ) := by
  obtain ⟨n,rfl⟩ := (index d).surjective i
  rw [index_degree]
  omega

/-- Even cohomological degree has the character of a single induced module. -/
theorem character_formula (q : ℕ) (μ : F.P) :
    Module.finrank K (d.extWeightSpace (reductive K) (2*q) μ) = Module.finrank K
      (d.schemeWeight (Induced.rep ((group K).separating_of_smooth (reductive K).smooth)
        d.weights (q • α d)) μ) := by
  obtain ⟨L,hL,hμ⟩ := (d.weights_and_degrees (reductive K)).character.formula (2*q)
  have he : L = {index d q} := by
    ext i
    rw [hL,row,Finset.mem_singleton]
  rw [hμ,he,Finset.sum_singleton,index_val]

theorem odd_character (q : ℕ) (μ : F.P) :
    Module.finrank K (d.extWeightSpace (reductive K) (2*q+1) μ) = 0 := by
  obtain ⟨L,hL,hμ⟩ := (d.weights_and_degrees (reductive K)).character.formula (2*q+1)
  have he : L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i h => no_odd_row d q i ((hL i).mp h))
  rw [hμ,he,Finset.sum_empty]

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

variable (K)

theorem theoremB :
    Nonempty (group K).Flag ∧ ∀ W : (group K).Flag, Nonempty W.Data ∧
      ∀ t : W.Data, t.IndexConventions (reductive K) ∧ t.WeightsAndDegrees (reductive K) ∧
        (group K).extAction_graded.ModuleShift (group K).extInternal t.D t.D := by
  obtain ⟨w,h⟩ := root_data_existence K (group K) (reductive K)
  exact ⟨w,fun W => ⟨h W,fun t => ⟨t.index_conventions _,t.weights_and_degrees _,
    t.derived_module_shift (reductive K)⟩⟩⟩

theorem theoremB_scheme :
    (∃ r, Nonempty ((group K).SchemePairs r)) ∧
    ∀ {r : ℕ} (f : (group K).SplitMap r) (hf : f.ClosedImmersion) (hm : f.Maximal)
      (U : (group K).SubgroupEquations) (hu : U.SchemeBorel), f.InSubgroup U →
        f.WeightsAt (reductive K) hf hm hu :=
  theoremBOnSchemePairs K (group K) ((group K).reductive_iff_scheme.mp (reductive K))

end
end CharTwo.PGL2
