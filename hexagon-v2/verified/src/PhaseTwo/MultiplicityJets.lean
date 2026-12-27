import PhaseTwo.MultiplicitySamuel

/-!
# Length of jets and the graded pieces of the tangent ring
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

variable {m : Ideal R}

def jetMap (K : Type) [Field K] [Algebra K R] (m : Ideal R) (q : ℕ) :
    (R ⧸ m^(q+1)) →ₗ[K] (R ⧸ m^q) :=
  (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right q.le_succ)).toLinearMap

theorem jetMap_surj (K : Type) [Field K] [Algebra K R] (m : Ideal R) (q : ℕ) :
    Function.Surjective (jetMap K m q) :=
  Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right q.le_succ)

theorem jetMap_zero (q : ℕ) (x : R) :
    jetMap K m q (Ideal.Quotient.mk _ x) = 0 ↔ x ∈ m ^ q :=
  Ideal.Quotient.eq_zero_iff_mem

theorem jet_equiv (K : Type) [Field K] [Algebra K R] (m : Ideal R) (q : ℕ) :
    Nonempty (piece K m q ≃ₗ[K] (jetMap K m q).ker) := by
  let l := ((m^q).restrictScalars K).subtype
  let f := initialLinear (W := adic m) l q (fun x => x.property)
  let g := (Ideal.Quotient.mkₐ K (m^(q+1))).toLinearMap.comp l
  have hf : f.range = piece K m q := by
    ext x
    rw [mem_piece]
    exact ⟨fun ⟨a,ha⟩ => ⟨a.val,a.property,ha⟩,
      fun ⟨a,ha,he⟩ => ⟨⟨a,ha⟩,he⟩⟩
  have hg : g.range = (jetMap K m q).ker := by
    ext y
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨a,rfl⟩
      exact (jetMap_zero q a.val).mpr a.property
    intro hy
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ y
    exact ⟨⟨x,(jetMap_zero q x).mp hy⟩,rfl⟩
  have hk : f.ker = g.ker := by
    ext a
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact (term_eq_zero_iff (adic m) (n := q) a.property).trans
      Ideal.Quotient.eq_zero_iff_mem.symm
  rw [← hf,← hg]
  exact ⟨(f.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hk)).trans
    g.quotKerEquivRange⟩

theorem tangent_noetherian (K : Type) [Field K] [Algebra K R] [Algebra.FiniteType K R]
    (m : Ideal R) : IsNoetherianRing (Tangent m) := by
  let := Family.finite_adic K m
  let := Algebra.FiniteType.of_surjective _ (Family.special_surjective K (adic m))
  exact Algebra.FiniteType.isNoetherianRing K _

theorem Rational.finite_piece [Algebra.FiniteType K R] (h : Rational K m) (q : ℕ) :
    Module.Finite K (piece K m q) := by
  let := h.finite (q+1)
  obtain ⟨e⟩ := jet_equiv K m q
  exact Module.Finite.of_injective e.toLinearMap e.injective

theorem hilbert_zero (K : Type) [Field K] [Algebra K R] (m : Ideal R) :
    hilbertSamuel K m 0 = 0 := by
  rw [hilbertSamuel,pow_zero,Ideal.one_eq_top,finrank_zero_of_subsingleton,Nat.cast_zero]

theorem Rational.hilbert_succ [Algebra.FiniteType K R] (h : Rational K m) (q : ℕ) :
    hilbertSamuel K m (q+1) =
      hilbertSamuel K m q + finrank K (jetMap K m q).ker := by
  let := h.finite (q+1)
  have he := (jetMap K m q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top_of_surjective _ (jetMap_surj K m q),finrank_top] at he
  unfold hilbertSamuel
  omega

theorem Rational.jet_count [Algebra.FiniteType K R] (h : Rational K m) :
    hilbertSamuel K m = count K (⊥ : Ideal (Tangent m)) := by
  funext q
  induction q with
  | zero => rw [hilbert_zero,count_zero]
  | succ q ih =>
    obtain ⟨e⟩ := jet_equiv K m q
    have he : relations K (⊥ : Ideal (Tangent m)) q = ⊥ := by
      ext a
      rw [mem_relations,Ideal.mem_bot,Submodule.mem_bot]
      exact ⟨fun ha => Subtype.ext ha,fun ha => congrArg Subtype.val ha⟩
    rw [h.hilbert_succ,ih,count_succ,layer,he,finrank_bot,Nat.cast_zero,sub_zero,e.finrank_eq]

end
end PhaseTwo.Multiplicity
