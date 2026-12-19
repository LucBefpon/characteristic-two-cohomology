import CharTwo.SymbolSLFrobenius
import CharTwo.SymbolSLOrder
import CharTwo.SymbolSLWeights

/-!
# Nonvacuity of the full statements at the matrix group SL₂

This application starts with the field alone. Reductivity, the
geometric hypotheses and the existence of all auxiliary choices
are proved. The lemmas in the imported modules identify the explicit
symbols, cochains and root datum in this example.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial

variable (K : Type) [Field K] [CharP K 2]

theorem exampleA :
    (∃ x y : (group K).Point K, x*y ≠ y*x) ∧
    (group K).Reductive ∧
    (group K).EvaluationAndSymbols (reductive K).smooth ∧
    (∀ (L : Type) [Field L] [Algebra K L] [CharP L 2], (group K).ScalarComparison L) ∧
    (∀ (n : ℕ) (p : P K), tate K p ∈ (group K).F n ↔ p ∈ O K ^ n) ∧
    (∀ (n : ℕ) (p : P K), cohomology K p ∈ (group K).FirstExtq n ↔ p.IsHomogeneous n) ∧
    (∀ (n : ℕ) (p : P K), cup K p ∈ (group K).Hq n ↔ p.IsHomogeneous n) :=
  ⟨noncommutative K,reductive K,theoremA K,fun L _ _ _ =>
    manuscript.scalar.base_change K (group K) L,tate_order K,cohomology_degree K,cup_degree K⟩

/-- Homomorphisms in both directions with arbitrary comparison data and other
connected reductive groups over this field. -/
theorem exampleA_natural {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {J : AffineGroup K A} (r : J.Reductive)
    (s : (group K).DerivedMaps (reductive K).smooth) (j : J.DerivedMaps r.smooth) :
    (∀ f : (group K).Hom J,
      (reductive K).comparisonActions.Natural r.comparisonActions f s j) ∧
    (∀ f : J.Hom (group K),
      r.comparisonActions.Natural (reductive K).comparisonActions f j s) :=
  ⟨fun f => (reductive K).rational_natural r f s j,
   fun f => r.rational_natural (reductive K) f j s⟩

variable [IsAlgClosed K]

theorem scheme_pair_rank (r : ℕ) (p : (group K).SchemePairs r) : r = 1 := by
  obtain ⟨⟨T,U⟩,ht,hu,hi⟩ := (group K).pairEquiv r p
  obtain ⟨V,⟨hv,he⟩,_⟩ := T.existsUnique_opposite (reductive K) ht hu hi
  let F : (group K).Flag := ⟨r,T,ht,U,V,hu,hv,he⟩
  obtain ⟨d⟩ := F.data_exists (reductive K)
  exact (rank d).1

theorem scheme_pairs_iff (r : ℕ) : Nonempty ((group K).SchemePairs r) ↔ r = 1 := by
  refine ⟨fun ⟨p⟩ => scheme_pair_rank K r p,?_⟩
  rintro rfl
  obtain ⟨j,⟨p⟩⟩ := (theoremB_scheme K).1
  exact scheme_pair_rank K j p ▸ Nonempty.intro p

theorem exampleB :
    Nonempty ((group K).SchemePairs 1) ∧ Nonempty (group K).Flag ∧
    ∀ F : (group K).Flag, Nonempty F.Data ∧ ∀ d : F.Data,
      d.IndexConventions (reductive K) ∧ d.WeightsAndDegrees (reductive K) ∧
      F.rank = 1 ∧ d.roots = {ω d + ω d} ∧ d.cascade = d.roots ∧
      (∀ q : ℕ, (index d q).val = q • ω d ∧
        d.height (index d q).val = q ∧ d.degree (index d q).val = q) ∧
      d.D = 2 ∧ (group K).extAction_graded.ModuleShift (group K).extInternal 2 2 := by
  obtain ⟨hf,h⟩ := theoremB K
  refine ⟨(scheme_pairs_iff K 1).mpr rfl,hf,fun F => ⟨(h F).1,fun d => ?_⟩⟩
  obtain ⟨hi,hw,_⟩ := (h F).2 d
  exact ⟨hi,hw,(rank d).1,roots d,cascade_all d,
    fun q => ⟨index_val d q,index_height d q,degree_multiple d q⟩,D_eq d,(canonical d).2⟩

end
end CharTwo.SL2
