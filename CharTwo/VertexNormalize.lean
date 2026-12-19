import CharTwo.VertexLine

/-!
# Linear Noether normalization

For any nontrivial finite type algebra over an algebraically closed field,
a finite set of generators admits linear combinations giving a polynomial
subalgebra over which the algebra is finite. Every change of coordinates
preserves the specified subspace of linear forms. The proof eliminates
one variable in a nonzero relation by the translated-line construction.
-/

noncomputable section
namespace CharTwo.Vertex.Normalize

open MvPolynomial
set_option autoImplicit false

variable {ι σ K A : Type} [Field K] [CommRing A] [Algebra K A]

abbrev base (K : Type) [Field K] [Algebra K A] (v : ι → A) :=
  Algebra.adjoin K (Set.range v)

theorem mem_base (v : ι → A) (i : ι) : v i ∈ base K v :=
  Algebra.subset_adjoin ⟨i,rfl⟩

/-- If all generators of an intermediate algebra are integral over
a smaller algebra, integrality over the intermediate algebra descends. -/
theorem descend_integral (v : ι → A) (B : Subalgebra K A) (hB : B ≤ base K v)
    [Algebra.IsIntegral (base K v) A] (hv : ∀ i, IsIntegral B (v i)) :
    Algebra.IsIntegral B A := by
  let := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  let : IsScalarTower B (base K v) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra.IsIntegral B (base K v) := by
    constructor
    rintro ⟨x,hx⟩
    apply IsIntegral.tower_bot (B := A) (show Function.Injective
      (algebraMap (base K v) A) from Subtype.val_injective)
    change IsIntegral B x
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact hv i
    | algebraMap k =>
      rw [IsScalarTower.algebraMap_apply K B A]
      exact isIntegral_algebraMap
    | add _ _ _ _ hx hy => exact hx.add hy
    | mul _ _ _ _ hx hy => exact hx.mul hy
  exact Algebra.IsIntegral.trans (base K v)

variable [IsAlgClosed K]

/-- Drop one linear coordinate after finding a monic relation in an
appropriate direction. -/
theorem eliminate [Finite ι] (v : ι → A) (L : Submodule K A) (hv : ∀ i, v i ∈ L)
    [Algebra.IsIntegral (base K v) A] (i : ι)
    {f : Poly ι K} (hf : f ≠ 0) (hz : aeval v f = 0) :
    ∃ w : {j : ι // j ≠ i} → A, (∀ j, w j ∈ L) ∧ Algebra.IsIntegral (base K w) A := by
  obtain ⟨n,c,hn,hc,he⟩ := good_direction i hf
  let t := (c i)⁻¹ • v i
  let d : ι → A := fun j => v j - c j • t
  let w : {j : ι // j ≠ i} → A := fun j => d j
  let B := base K w
  have hd (j : ι) : d j ∈ B := by
    by_cases h : j = i
    · rw [h,show d i = 0 from by unfold d t;rw [smul_inv_smul₀ hc,sub_self]]
      exact B.zero_mem
    exact mem_base w ⟨j,h⟩
  let u : ι → B := fun j => ⟨d j,hd j⟩
  have huv (j : ι) : v j = algebraMap B A (u j) + c j • t :=
    (sub_add_cancel _ _).symm
  have ht : IsIntegral B t := integral_line v u c t huv hz hn he
  refine ⟨w,fun j => L.sub_mem (hv j) (L.smul_mem _ (L.smul_mem _ (hv i))),?_⟩
  have hB : B ≤ base K v := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact (base K v).sub_mem (mem_base v j)
      ((base K v).smul_mem ((base K v).smul_mem (mem_base v i) _) _)
  apply descend_integral v B hB
  intro j
  rw [huv j]
  exact isIntegral_algebraMap.add (ht.smul _)

/-- The output records the actual finite polynomial map and that its
coordinates are linear forms in the prescribed space. -/
def Normalized (L : Submodule K A) (w : σ → A) : Prop :=
  (∀ i, w i ∈ L) ∧ Function.Injective (aeval (R := K) w) ∧
    (aeval (R := K) w).toRingHom.Finite

omit [IsAlgClosed K] in
theorem finite_aeval [Algebra.FiniteType K A] (v : ι → A)
    [Algebra.IsIntegral (base K v) A] : (aeval (R := K) v).toRingHom.Finite := by
  let : Algebra.FiniteType (base K v) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType K (base K v) A
  have hfin : Module.Finite (base K v) A := Algebra.IsIntegral.finite
  have hrange : Module.Finite (aeval (R := K) v).range A := by
    rw [aeval_range]
    exact hfin
  exact (RingHom.finite_algebraMap.mpr hrange).comp
    (RingHom.Finite.of_surjective (aeval (R := K) v).rangeRestrict.toRingHom
      (aeval (R := K) v).rangeRestrict_surjective)

variable [Nontrivial A] [Algebra.FiniteType K A]

theorem normalize_core (L : Submodule K A) (fuel : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι < fuel →
      ∀ v : ι → A, (∀ i, v i ∈ L) → Algebra.IsIntegral (base K v) A →
        ∃ (σ : Type) (_ : Fintype σ) (w : σ → A), Normalized L w := by
  classical
  induction fuel with
  | zero => intro ι _ h; omega
  | succ n ih =>
    intro ι _ hsize v hv hI
    by_cases hi : Function.Injective (aeval (R := K) v)
    · exact ⟨ι,inferInstance,v,hv,hi,finite_aeval v⟩
    have hne : Nonempty ι := by
      by_contra hn
      let : IsEmpty ι := not_nonempty_iff.mp hn
      exact hi (aeval_injective_iff_of_isEmpty.mpr (algebraMap K A).injective)
    obtain ⟨i⟩ := hne
    rw [injective_iff_map_eq_zero] at hi
    obtain ⟨f,hf⟩ := not_forall.mp hi
    obtain ⟨hz,hf⟩ := Classical.not_imp.mp hf
    obtain ⟨w,hw,hi⟩ := eliminate v L hv i hf hz
    have hs : Fintype.card {j : ι // j ≠ i} < Fintype.card ι :=
      Fintype.card_subtype_lt (x := i) (by simp)
    exact ih _ (by omega) w hw hi

/-- Linear Noether normalization, with the generating map made explicit. -/
theorem normalize [Fintype ι] (v : ι → A) (L : Submodule K A)
    (hv : ∀ i, v i ∈ L) (hg : Function.Surjective (aeval (R := K) v)) :
    ∃ (σ : Type) (_ : Fintype σ) (w : σ → A), Normalized L w := by
  have hi : Algebra.IsIntegral (base K v) A := by
    constructor
    intro a
    obtain ⟨p,rfl⟩ := hg a
    have hm : aeval v p ∈ base K v := by
      rw [base,← aeval_range]
      exact ⟨p,rfl⟩
    exact isIntegral_algebraMap (R := ↥(base K v)) (x := ⟨_,hm⟩)
  exact normalize_core L (Fintype.card ι+1) ι (by omega) v hv hi

end CharTwo.Vertex.Normalize
