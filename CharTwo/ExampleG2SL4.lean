import CharTwo.ExampleG2SL4Cone

/-!
# Example 10.6 (`ex:change-type`): Comparison of types `G₂` and `A₃` / `SL₄` in characteristic 2

Umbrella module assembling the complete formalization of Example 10.6 (`degrees.tex` lines
258–287):

- `exampleChangeType_anyField`: Field-independent results valid over EVERY characteristic-2 field `K`:
  concrete reductive group `SL₄`, restricted Lie isomorphism `g₂(K) ≃ psl₄(K) := sl₄(K) ⧸ K·I₄`,
  zero center and automatic restrictedness, cascade adjoint ranks (`7` on `sl₄` vs `6` on `psl₄`),
  graded cohomology isomorphisms `H(g₂) ≃ H(psl₄) ≃ H_{SL₄} ≃ FirstExt_{SL₄}` compatible with
  evaluation and injective reduced nullcone pullbacks, and quadratic spanning `k[N_{SL₄}] = k[N] + u·k[N]`.
- `exampleChangeType`: Complete theorem over EVERY algebraically closed characteristic-2 field `K`,
  adding concrete `SL₄` root datum (`A₃`, simply connected, `r = 2, t₀ = 1, f = 1`, field degree `2`),
  unique square-zero lifts on geometric points, unconditional concrete free rank-2 basis
  `k[N_{SL₄}] = k[N_{g₂}] ⊕ u·k[N_{g₂}]` with field degree `2` and `[Frac H(g₂) : k(N_{g₂})²] = 4`,
  AND the full group-level comparison for EVERY connected reductive group `G` of type `G₂`
  (`r = 2, t₀ = 0, f = 2`, field degree `4`) equipped with ANY bare Lie algebra isomorphism
  `G.lie ≃ psl₄(K)` and ANY linear section `s : G.lie → (SL4.group K).lie`.
-/
namespace CharTwo.G2SL4
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial CharTwo.DegreeTable

attribute [local instance] SL4.finite_type

/-- Complete field-independent package for Example 10.6 over ANY characteristic-2 field `K`. -/
structure ExampleChangeTypeAnyField (K : Type) [Field K] [CharP K 2] : Prop where
  sl4_reductive : (SL4.group K).Reductive
  sl4_lie_dim : Module.finrank K (SL4.group K).lie = 15
  psl4_dim : Module.finrank K (psl4 K) = 14
  g2_iso_psl4 : Nonempty (RestrictedLie.Equiv (g2RLie K) (psl4RLie K))
  psl4_center_zero : ∀ z : psl4 K, (∀ w : psl4 K, (psl4RLie K).bracket z w = 0) → z = 0
  g2_center_zero : ∀ z : g2Lie K, (∀ w : g2Lie K, (g2RLie K).bracket z w = 0) → z = 0
  I4_central_toral : (∀ x, (sl4RLie K).bracket (I4 K) x = 0) ∧
    (sl4RLie K).rsq (I4 K) = I4 K ∧ I4 K ≠ 0
  cascade_ranks :
    (sl4RLie K).rsq (cascadeX K) = 0 ∧
    (sl4RLie K).bracket (cascadeX K) (cascadeY K) = I4 K ∧
    Module.finrank K (LinearMap.range ((sl4RLie K).bracket (cascadeX K))) = 7 ∧
    Module.finrank K (LinearMap.range ((psl4RLie K).bracket (projPsl4 K (cascadeX K)))) = 6
  cohom_psl4_graded : ∀ q x,
    cohomPsl4ToSl4 K x ∈ (SL4.group K).Hq q ↔
      x ∈ (psl4D K).piece (homogeneousSubmodule (Fin 14) K q)
  cohom_g2_graded : ∀ q x,
    cohomG2ToSl4 K x ∈ (SL4.group K).Hq q ↔
      x ∈ (g2D K).piece (homogeneousSubmodule (Fin 14) K q)
  cohom_g2_ext_graded : ∀ q x,
    cohomG2ToSl4Ext K x ∈ (SL4.group K).FirstExtq q ↔
      x ∈ (g2D K).piece (homogeneousSubmodule (Fin 14) K q)
  cohom_eval_compat :
    (∀ x, (SL4.group K).evalH (cohomPsl4ToSl4 K x) = pullConePsl4ToSl4 K ((psl4D K).eval x)) ∧
    (∀ x, (SL4.group K).evalH (cohomG2ToSl4 K x) = pullConeG2ToSl4 K ((g2D K).eval x))
  cone_pullback_injective :
    Function.Injective (pullConePsl4ToSl4 K) ∧ Function.Injective (pullConeG2ToSl4 K)
  cone_quadratic_span :
    (uSL4 K) ^ 2 = pullConePsl4ToSl4 K (cPsl4 K) ∧
    (uSL4 K) ^ 2 = pullConeG2ToSl4 K (cG2 K) ∧
    (∀ y : (SL4.group K).Cone, ∃ a b : psl4Cone K,
      y = pullConePsl4ToSl4 K a + pullConePsl4ToSl4 K b * uSL4 K) ∧
    (∀ y : (SL4.group K).Cone, ∃ a b : g2Cone K,
      y = pullConeG2ToSl4 K a + pullConeG2ToSl4 K b * uSL4 K)

theorem exampleChangeType_anyField (K : Type) [Field K] [CharP K 2] :
    ExampleChangeTypeAnyField K where
  sl4_reductive := SL4.reductive K
  sl4_lie_dim := SL4.lie_dimension K
  psl4_dim := finrank_psl4 K
  g2_iso_psl4 := ⟨g2LieIso K⟩
  psl4_center_zero := psl4_center_zero K
  g2_center_zero := g2Lie_center_zero K
  I4_central_toral := ⟨I4_central K, I4_toral K, I4_ne_zero K⟩
  cascade_ranks :=
    ⟨cascadeX_rsq K, cascadeX_bracket_cascadeY K,
      finrank_range_ad_cascadeX_sl4 K, finrank_range_ad_cascadeX_psl4 K⟩
  cohom_psl4_graded := cohomPsl4ToSl4_degree K
  cohom_g2_graded := cohomG2ToSl4_degree K
  cohom_g2_ext_graded := cohomG2ToSl4Ext_degree K
  cohom_eval_compat := ⟨evalH_cohomPsl4ToSl4 K, evalH_cohomG2ToSl4 K⟩
  cone_pullback_injective := ⟨pullConePsl4ToSl4_injective K, pullConeG2ToSl4_injective K⟩
  cone_quadratic_span := ⟨uSL4_sq_psl4 K, uSL4_sq_g2 K, uSL4_span_psl4 K, uSL4_span_g2 K⟩

/-- Complete theorem for Example 10.6 (`ex:change-type`, `degrees.tex` L258–287) over ANY
algebraically closed characteristic-2 field `K`. -/
structure ExampleChangeType (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] : Prop where
  anyField : ExampleChangeTypeAnyField K
  sl4_typeA3 : Nonempty (HasType (SL4.stdData K) (typeA 3))
  sl4_simplyConnected : Nonempty (SimplyConnected (SL4.stdData_hasType K))
  sl4_invariants :
    (SL4.stdData K).N = 6 ∧ (SL4.stdData K).r = 2 ∧ (SL4.stdData K).D = 8 ∧
    (SL4.stdData K).t₀ = 1 ∧ (SL4.stdData K).f = 1
  sl4_field_degree_H :
    letI : IsDomain (SL4.group K).Cone := SL4.cone_isDomain K
    letI : IsDomain (SL4.group K).H := SL4.H_isDomain K
    Degree.degree (sqMapH (SL4.group K) (SL4.reductive K))
      (sqMapH_injective (SL4.group K) (SL4.reductive K)) = 2
  sl4_field_degree_Ext :
    letI : IsDomain (SL4.group K).Cone := SL4.cone_isDomain K
    letI : IsDomain (SL4.group K).FirstExt := SL4.firstExt_isDomain K
    Degree.degree (sqMapExt (SL4.group K) (SL4.reductive K))
      (sqMapExt_injective (SL4.group K) (SL4.reductive K)) = 2
  unique_squareZero_lift_psl4 :
    ∀ z : psl4 K, (psl4RLie K).rsq z = 0 →
      ∃! M : SL4.sl4 K, M.val * M.val = 0 ∧ projPsl4 K M = z
  concrete_cone_free_psl4 :
    (letI := (pullConePsl4ToSl4 K).toRingHom.toAlgebra;
      ∃ b : Module.Basis (Fin 2) (psl4Cone K) (SL4.group K).Cone, b 0 = 1 ∧ b 1 = uSL4 K) ∧
    (pullConePsl4ToSl4 K).toRingHom.Finite ∧
    (letI : IsDomain (psl4Cone K) := psl4Cone_isDomain K;
      letI : IsDomain (SL4.group K).Cone := SL4.cone_isDomain K;
      Degree.degree (pullConePsl4ToSl4 K).toRingHom
        (pullConePsl4ToSl4_injective K) = 2) ∧
    (letI : IsDomain (psl4Cone K) := psl4Cone_isDomain K;
      letI : IsDomain (psl4D K).H := psl4H_isDomain K;
      Degree.degree (R := psl4Cone K) (S := (psl4D K).H)
        (sqMapDiff (psl4D K) (eval_psl4D_injective K))
        (sqMapDiff_injective (psl4D K) (eval_psl4D_injective K)) = 4)
  concrete_cone_free_g2 :
    (letI := (pullConeG2ToSl4 K).toRingHom.toAlgebra;
      ∃ b : Module.Basis (Fin 2) (g2Cone K) (SL4.group K).Cone, b 0 = 1 ∧ b 1 = uSL4 K) ∧
    (pullConeG2ToSl4 K).toRingHom.Finite ∧
    (letI : IsDomain (g2Cone K) := g2Cone_isDomain K;
      letI : IsDomain (SL4.group K).Cone := SL4.cone_isDomain K;
      Degree.degree (pullConeG2ToSl4 K).toRingHom
        (pullConeG2ToSl4_injective K) = 2) ∧
    (letI : IsDomain (g2Cone K) := g2Cone_isDomain K;
      letI : IsDomain (g2D K).H := g2H_isDomain K;
      Degree.degree (R := g2Cone K) (S := (g2D K).H)
        (sqMapDiff (g2D K) (eval_g2D_injective K))
        (sqMapDiff_injective (g2D K) (eval_g2D_injective K)) = 4)
  group_level_G2 :
    ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      (G : AffineGroup K A) (redG : G.Reductive) (F : G.Flag) (dG : F.Data)
      (htG : HasType dG typeG2),
      (Nonempty (SimplyConnected htG) ↔ IsAdjoint dG) ∧
      (SimplyConnected htG →
        (dG.N = 6 ∧ dG.r = 2 ∧ dG.D = 8 ∧ dG.t₀ = 0 ∧ dG.f = 2) ∧
        (letI : IsDomain G.Cone := reductive_cone_isDomain G redG F dG;
          letI : IsDomain G.H := reductive_H_isDomain G redG F dG;
          Degree.degree (sqMapH G redG) (sqMapH_injective G redG) = 4) ∧
        (letI : IsDomain G.Cone := reductive_cone_isDomain G redG F dG;
          letI : IsDomain G.FirstExt := reductive_firstExt_isDomain G redG F dG;
          Degree.degree (sqMapExt G redG) (sqMapExt_injective G redG) = 4) ∧
        ∀ (L : LieIsoPsl4 G),
          (∀ x : G.lie, L.equiv (G.rsq x) = (psl4RLie K).rsq (L.equiv x)) ∧
          (∀ z : G.lie, G.rsq z = 0 →
            ∃! x : (SL4.group K).lie, (SL4.group K).rsq x = 0 ∧ L.sl4ToG x = z) ∧
          (∀ q x, L.cohomH x ∈ (SL4.group K).Hq q ↔ x ∈ G.Hq q) ∧
          (∀ q x, L.cohomExt x ∈ (SL4.group K).FirstExtq q ↔ x ∈ G.FirstExtq q) ∧
          (∀ x, (SL4.group K).evalH (L.cohomH x) = L.pullCone (G.evalH x)) ∧
          (∀ x, ((SL4.reductive K).extEvaluation (L.cohomExt x)).val =
            L.pullCone ((redG.extEvaluation x).val)) ∧
          Function.Injective L.pullCone ∧
          (letI : IsDomain G.Cone := reductive_cone_isDomain G redG F dG;
            letI : IsDomain (SL4.group K).Cone := SL4.cone_isDomain K;
            Degree.degree L.pullCone.toRingHom (L.pullCone_injective redG) = 2) ∧
          ∀ (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z),
            (L.uCone s hs) ^ 2 = L.pullCone (L.cCone s hs) ∧
            (∀ (z : G.lie) (hz : G.rsq z = 0),
              coneEval z hz (L.cCone s hs) = L.sectionCoord s hs ((SL4.group K).rsq (s z))) ∧
            (letI := L.pullCone.toRingHom.toAlgebra;
              ∃ b : Module.Basis (Fin 2) G.Cone (SL4.group K).Cone,
                b 0 = 1 ∧ b 1 = L.uCone s hs) ∧
            L.pullCone.toRingHom.Finite)

theorem exampleChangeType (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    ExampleChangeType K where
  anyField := exampleChangeType_anyField K
  sl4_typeA3 := ⟨SL4.stdData_hasType K⟩
  sl4_simplyConnected := ⟨SL4.stdData_simplyConnected K⟩
  sl4_invariants := SL4.stdData_invariants K
  sl4_field_degree_H := SL4.sqMapH_field_degree K
  sl4_field_degree_Ext := SL4.sqMapExt_field_degree K
  unique_squareZero_lift_psl4 := psl4_unique_squareZero_lift K
  concrete_cone_free_psl4 :=
    ⟨⟨psl4ConeFreeBasis K, psl4ConeFreeBasis_zero K, psl4ConeFreeBasis_one K⟩,
      pullConePsl4ToSl4_finite K,
      pullConePsl4ToSl4_field_degree K,
      psl4_sqMap_field_degree K⟩
  concrete_cone_free_g2 :=
    ⟨⟨g2ConeFreeBasis K, g2ConeFreeBasis_zero K, g2ConeFreeBasis_one K⟩,
      pullConeG2ToSl4_finite K,
      pullConeG2ToSl4_field_degree K,
      g2_sqMap_field_degree K⟩
  group_level_G2 := by
    intro A _ _ _ G redG F dG htG
    refine ⟨simplyConnected_iff_isAdjoint_G2 redG htG, fun scG => ?_⟩
    refine ⟨typeG2_invariants redG htG scG,
      typeG2_sqMapH_field_degree redG htG scG,
      typeG2_sqMapExt_field_degree redG htG scG,
      fun L => ?_⟩
    refine ⟨L.map_rsq, L.unique_squareZero_lift, L.cohomH_degree, L.cohomExt_degree,
      L.evalH_cohomH, L.extEvaluation_cohomExt redG, L.pullCone_injective redG,
      L.pullCone_field_degree redG htG scG, fun s hs => ?_⟩
    exact ⟨L.cone_u_sq s hs, L.coneEval_cCone s hs,
      ⟨L.coneFreeBasis redG htG scG s hs,
        L.coneFreeBasis_zero redG htG scG s hs,
        L.coneFreeBasis_one redG htG scG s hs⟩,
      L.pullCone_finite redG htG scG s hs⟩

end
end CharTwo.G2SL4
