import CharTwo.ExampleSpinMinuscule
import CharTwo.ExampleSpinE7Dim
import CharTwo.ExampleSpinChevalley
import CharTwo.ExampleSpinPartitions
import CharTwo.ExampleSpinDeterminant
import CharTwo.ExampleSpinPfaffian
import CharTwo.ExampleSpinBn
import CharTwo.ExampleSpinE7Cubic

/-!
# Umbrella Module: Minuscule Dimension (`ex:eseven`, `dim ∇(ω₇) = 56`) and Example 10.8 (`ex:spin`)

This top-level module collects the complete formalization of:

## Part 1: General Minuscule Weight Dimension Theorem & `E₇` `dim = 56` (`ex:eseven`)
- `isMinuscule_finrank_nabla` / `minuscule_finrank_nabla`: for every connected reductive group `G`
  over an algebraically closed field `K` of characteristic `2`, every flag `F : G.Flag`, every
  `d : F.Data`, and every minuscule dominant weight `λ : F.P` with `d.nabla λ ≠ ⊥`,
  every weight in `W · λ` has multiplicity `1` and `Module.finrank K ↥(d.nabla λ) = (weylOrbit d λ).card`.
- `e7_dim_56`: for every simply connected reductive group `G` of type `E₇` over an algebraically
  closed characteristic-two field `K`:
  - `G.FirstExtq 1 = ⊥ ∧ G.Hq 1 = ⊥`,
  - `Module.finrank K ↥(d.nabla (sc.omega 6)) = 56`,
  - `Module.finrank K ↥(G.FirstExtq 3) = 56` and `Module.finrank K ↥(G.Hq 3) = 56`,
  - backed by the 27-root lowering completeness lemma `e7_lowering_27`, the stabilizer ratio
    `126 * |W(D₆)| = 56 * 72 * |W(A₅)|` (`e7_orbit_stabilizer_ratio`), and the 56-element Weyl
    orbit `e7_weylOrbit_eq`.
- `e7_weyl_translates_basis`: the 56 Weyl translates of any nonzero highest weight vector in
  `Ext³_{G₁}(k, k)` or `H³(G₁, k)` form an explicit `K`-basis indexed by `W(E₇) · ω₇`.

## Part 2: Example 10.8 (`ex:spin`) — Partition Cocycles, Determinants, Pfaffians, and the 45-Term `E₇` Cubic
- General simply laced self-dual minuscule root-partition theorem (`ExampleSpinPartitions`):
  `2(λ, λ) = d(λ)`, orthogonality of every `d(λ)`-element multiset summing to `2λ`,
  `chevDer`-cocycle on full `g`, `borelDer`-cocycle on `Lie B⁻`, `U`-invariance,
  cascade evaluation `= 1`, uniqueness, and the reductive-group `a_λ` evaluation bridge
  `group_eval_minus_prod`.
- Case 1 (`SL_{2m}`, `m ≥ 1`): bijection with `Equiv.Perm (Fin m)` (`m!` terms), `partPoly = Matrix.det`
  of the lower-left `m × m` block (`ExampleSpinDeterminant`).
- Case 2 (`D_{2m}`, `m ≥ 2`, and explicit `D₄`): bijection with `PerfectMatching m` (`(2m - 1)!!`
  terms), `partPoly = pfaffian` (`ExampleSpinPfaffian`).
- Case 3 (`B_n`, `n ≥ 3`, `B_{4j+1}`, `B₃`, `B₄`): multiset characterization, bijection with
  `PerfectMatching ⌈n/2⌉`, direct `chevDer = 0`/`borelDer = 0` cocycle, `U`-invariance,
  cascade evaluation `= 1`, and odd-degree spin cocycle in `B_{4j+1}` (`ExampleSpinBn`).
- Case 4 (`E₇` 45-term cubic, 56 Weyl translates, and Atamanova–Luzgarev `E₈` matching):
  exact 45-term enumeration supported on the 27 roots with `c₇ = 1` (each in 5 triples),
  perpendicular `D₆` 5-pair decomposition, cocycle on full `e₇` and all 56 Weyl translates,
  and the exact `56 × 45` Atamanova–Luzgarev `E₈` grade-1 matching (`ExampleSpinE7Cubic`).
-/

namespace CharTwo.Spin
noncomputable section
set_option autoImplicit false

open CharTwo.DegreeTable CharTwo.AffineGroup CharTwo.Lattice

/-- Complete Part 2 (`ex:spin`) cocycle suite, valid over **every** characteristic-two field `K`. -/
theorem exampleSpin_cocycles (K : Type) [Field K] [CharP K 2] :
    -- 1. General simply laced self-dual minuscule partition cocycle theorem
    (∀ {n : ℕ} (R : CartanSystem n) (w : Fin n → ℤ),
      IsSimplyLaced R → IsSelfDualMinuscule R w →
        R.B (twoLamVec R w) (twoLamVec R w) = 2 * (cascadeSupport R w).card ∧
        (∀ M : Multiset ↥R.posRoots, M.card = (cascadeSupport R w).card →
          (M.map Subtype.val).sum = twoLamVec R w →
          (∀ β ∈ M, wtPair w β.val = 1) ∧ M.Nodup ∧
          (∀ β ∈ M, ∀ γ ∈ M, β ≠ γ → R.B β.val γ.val = 0)) ∧
        chevDer R K (partPoly R K (minPartSet R w)) = 0 ∧
        borelDer R K (partPolyBorel R K (minPartSet R w)) = 0 ∧
        (∀ (α : ↥R.posRoots) (t : K),
          posRootAction R K α t (partPolyQB R K (minPartSet R w)) =
            partPolyQB R K (minPartSet R w)) ∧
        cascadeEval R K (partPoly R K (minPartSet R w)) = 1) ∧
    -- 2. Case 1: SL_{2m} (m ≥ 1) lower-left m × m determinant
    (∀ (m : ℕ) (hm : 1 ≤ m),
      (minPartSet (typeA (2 * m - 1)) (midWeightA m hm)).card = Nat.factorial m ∧
      partPoly (typeA (2 * m - 1)) K (minPartSet (typeA (2 * m - 1)) (midWeightA m hm)) =
        Matrix.det (lowerLeftMatrix K m hm) ∧
      chevDer (typeA (2 * m - 1)) K (Matrix.det (lowerLeftMatrix K m hm)) = 0 ∧
      borelDer (typeA (2 * m - 1)) K (Matrix.det (lowerLeftMatrixBorel K m hm)) = 0 ∧
      (∀ (α : ↥(typeA (2 * m - 1)).posRoots) (t : K),
        posRootAction (typeA (2 * m - 1)) K α t (Matrix.det (lowerLeftMatrixQB K m hm)) =
          Matrix.det (lowerLeftMatrixQB K m hm)) ∧
      cascadeEval (typeA (2 * m - 1)) K (Matrix.det (lowerLeftMatrix K m hm)) = 1) ∧
    -- 3. Case 2: D_{2m} (m ≥ 2) and explicit D₄ spin Pfaffians
    ((∀ (m : ℕ) (hm : 2 ≤ m),
      (minPartSet (typeD (2 * m) (by omega)) (spinWeightD m hm)).card = doubleFactorial (2 * m - 1) ∧
      partPoly (typeD (2 * m) (by omega)) K
          (minPartSet (typeD (2 * m) (by omega)) (spinWeightD m hm)) =
        pfaffian (pfaffianMatrixD K m hm) ∧
      chevDer (typeD (2 * m) (by omega)) K (pfaffian (pfaffianMatrixD K m hm)) = 0 ∧
      borelDer (typeD (2 * m) (by omega)) K (pfaffian (pfaffianMatrixDBorel K m hm)) = 0 ∧
      (∀ (α : ↥(typeD (2 * m) (by omega)).posRoots) (t : K),
        posRootAction (typeD (2 * m) (by omega)) K α t (pfaffian (pfaffianMatrixDQB K m hm)) =
          pfaffian (pfaffianMatrixDQB K m hm)) ∧
      cascadeEval (typeD (2 * m) (by omega)) K (pfaffian (pfaffianMatrixD K m hm)) = 1) ∧
     ((minPartSet (typeD 4 (by omega)) (spinWeightD 2 le_rfl)).card = 3 ∧
      (cascadeSupport (typeD 4 (by omega)) (spinWeightD 2 le_rfl)).card = 2 ∧
      chevDer (typeD 4 (by omega)) K (pfaffian (pfaffianMatrixD K 2 le_rfl)) = 0 ∧
      borelDer (typeD 4 (by omega)) K (pfaffian (pfaffianMatrixDBorel K 2 le_rfl)) = 0 ∧
      cascadeEval (typeD 4 (by omega)) K (pfaffian (pfaffianMatrixD K 2 le_rfl)) = 1)) ∧
    -- 4. Case 3: B_n (n ≥ 3), B_{4j+1} (j ≥ 1), and explicit B₃, B₄ spin Pfaffians
    ((∀ (n : ℕ) (hn : 3 ≤ n),
      (minPartSet (typeB n) (spinWeightB n hn)).card = doubleFactorial (2 * halfB n - 1) ∧
      partPoly (typeB n) K (minPartSet (typeB n) (spinWeightB n hn)) =
        pfaffian (pfaffianMatrixB K n) ∧
      chevDer (typeB n) K (pfaffian (pfaffianMatrixB K n)) = 0 ∧
      borelDer (typeB n) K (pfaffian (pfaffianMatrixBBorel K n)) = 0 ∧
      (∀ (α : ↥(typeB n).posRoots) (t : K),
        posRootAction (typeB n) K α t (pfaffian (pfaffianMatrixBQB K n)) =
          pfaffian (pfaffianMatrixBQB K n)) ∧
      cascadeEval (typeB n) K (pfaffian (pfaffianMatrixB K n)) = 1) ∧
     (∀ (j : ℕ) (hj : 1 ≤ j),
      halfB (4 * j + 1) = 2 * j + 1 ∧
      (minPartSet (typeB (4 * j + 1)) (spinWeightB (4 * j + 1) (by omega))).card =
        doubleFactorial (4 * j + 1) ∧
      chevDer (typeB (4 * j + 1)) K (pfaffian (pfaffianMatrixB K (4 * j + 1))) = 0 ∧
      borelDer (typeB (4 * j + 1)) K (pfaffian (pfaffianMatrixBBorel K (4 * j + 1))) = 0 ∧
      cascadeEval (typeB (4 * j + 1)) K (pfaffian (pfaffianMatrixB K (4 * j + 1))) = 1) ∧
     ((minPartSet (typeB 3) (spinWeightB 3 le_rfl)).card = 3 ∧
      chevDer (typeB 3) K (pfaffian (pfaffianMatrixB K 3)) = 0 ∧
      borelDer (typeB 3) K (pfaffian (pfaffianMatrixBBorel K 3)) = 0 ∧
      cascadeEval (typeB 3) K (pfaffian (pfaffianMatrixB K 3)) = 1) ∧
     ((minPartSet (typeB 4) (spinWeightB 4 (by omega))).card = 3 ∧
      chevDer (typeB 4) K (pfaffian (pfaffianMatrixB K 4)) = 0 ∧
      borelDer (typeB 4) K (pfaffian (pfaffianMatrixBBorel K 4)) = 0 ∧
      cascadeEval (typeB 4) K (pfaffian (pfaffianMatrixB K 4)) = 1)) ∧
    -- 5. Case 4: E₇ 45-term cubic, perpendicular D₆ 5 pairs, 56 Weyl translates, Atamanova–Luzgarev E₈
    (((minPartSet typeE7 (unitVec 6)).card = 45 ∧
      (∀ S ∈ minPartSet typeE7 (unitVec 6), ∀ β ∈ S, β.val 6 = 1) ∧
      (∀ β : ↥typeE7.posRoots, β.val 6 = 1 →
        ((minPartSet typeE7 (unitVec 6)).filter (fun S => β ∈ S)).card = 5)) ∧
     ((Finset.univ.filter (fun β : ↥typeE7.posRoots =>
        typeE7.B β.val (ofList 7 [2, 2, 3, 4, 3, 2, 1]) = 0)).card = 30 ∧
      ((Finset.powersetCard 2 (Finset.univ.filter (fun β : ↥typeE7.posRoots =>
        typeE7.B β.val (ofList 7 [2, 2, 3, 4, 3, 2, 1]) = 0))).filter
        (fun p => (∑ β ∈ p, β.val) = twoLamVec typeE7 (unitVec 6) - ofList 7 [2, 2, 3, 4, 3, 2, 1])).card = 5) ∧
     (chevDer typeE7 K (e7Cubic K) = 0 ∧
      borelDer typeE7 K (e7CubicBorel K) = 0 ∧
      (∀ (α : ↥typeE7.posRoots) (t : K), posRootAction typeE7 K α t (e7CubicQB K) = e7CubicQB K) ∧
      cascadeEval typeE7 K (e7Cubic K) = 1) ∧
     (∀ idx : Fin 56,
      let w := weylWordEquiv typeE7 (e7BFSWord 60 idx.val)
      let v : Fin 7 → ℤ := w (twoLamVec typeE7 (unitVec 6))
      (signedTriplesE7 v).card = 45 ∧
      chevDer typeE7 K (signedPartPoly typeE7 K (signedTriplesE7 (-v))) = 0) ∧
     ((typeE8.posRoots.filter (fun δ => δ 7 = 1)).card = 56 ∧
      alTarget (unitVec 7) = -twoLamVec typeE7 (unitVec 6) ∧
      signedTriplesE7 (alTarget (unitVec 7)) =
        (minPartSet typeE7 (unitVec 6)).image (Finset.image (fun β => (false, β))) ∧
      (∃ e : ↥(typeE8.posRoots.filter (fun δ => δ 7 = 1)) ≃ Fin 56,
        ∀ δ : ↥(typeE8.posRoots.filter (fun δ => δ 7 = 1)),
          let v := weylWordEquiv typeE7 (e7BFSWord 60 (e δ).val) (twoLamVec typeE7 (unitVec 6))
          ((2 : ℤ) • δ.val - ofList 8 e8ThetaL) 7 = 0 ∧
          alTarget δ.val = -v ∧
          (signedTriplesE7 (alTarget δ.val)).card = 45))) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n R w hSL hM
    exact ⟨simplyLaced_norm_eq_deg hSL hM,
      fun M hcard hsum => simplyLaced_partition_orthogonal hSL hM M hcard hsum,
      simplyLaced_partPoly_cocycle hSL hM,
      simplyLaced_partPoly_borel_cocycle hSL hM,
      fun α t => simplyLaced_partPoly_U_invariant hSL hM α t,
      simplyLaced_partPoly_cascadeEval hSL hM⟩
  · intro m hm
    obtain ⟨hc1, hc2, hc3, hc4⟩ := typeA_det_cocycle K m hm
    exact ⟨typeA_mid_partSet_card m hm, (typeA_partPoly_eq_det K m hm).1, hc1, hc2, hc3, hc4⟩
  · intro m hm
    obtain ⟨hc1, hc2, hc3, hc4⟩ := typeD_pfaffian_cocycle K m hm
    exact ⟨typeD_spin_partSet_card m hm, (typeD_partPoly_eq_pfaffian K m hm).1, hc1, hc2, hc3, hc4⟩
  · obtain ⟨h1, h2, _, h4, h5, h6⟩ := typeD4_spin_explicit K
    exact ⟨h1, h2, h4, h5, h6⟩
  · intro n hn
    obtain ⟨hc1, hc2⟩ := typeB_pfaffian_cocycle K n hn
    exact ⟨typeB_spin_partSet_card n hn, (typeB_partPoly_eq_pfaffian K n hn).1, hc1, hc2,
      fun α t => typeB_pfaffian_U_invariant K n α t, typeB_pfaffian_cascadeEval K n hn⟩
  · intro j hj
    obtain ⟨h1, h2, _, h4, h5, _, h7⟩ := typeB_4j1_spin_cocycle K j hj
    exact ⟨h1, h2, h4, h5, h7⟩
  · obtain ⟨h1, _, _, h4, h5, h6⟩ := typeB3_spin_explicit K
    exact ⟨h1, h4, h5, h6⟩
  · obtain ⟨h1, _, _, h4, h5, h6⟩ := typeB4_spin_explicit K
    exact ⟨h1, h4, h5, h6⟩
  · obtain ⟨_, h2, h3, h4⟩ := e7_minPartSet_card_45
    exact ⟨h2, h3, h4⟩
  · obtain ⟨h1, _, _, h4⟩ := e7_perp_D6_five_pairs
    exact ⟨h1, h4⟩
  · exact e7_cubic_cocycle K
  · intro idx
    obtain ⟨_, _, h3, _, h5, _⟩ := e7_56_weyl_translates K idx
    exact ⟨h3, h5⟩
  · obtain ⟨h1, ⟨_, h2b, _, h2d⟩, e, he⟩ := e8_atamanova_luzgarev_matching
    exact ⟨h1, h2b, h2d, e, fun δ =>
      ⟨(he δ).1, (he δ).2.1, (he δ).2.2.1⟩⟩

/-- Complete Part 1 (`ex:eseven`) + 56 Weyl translates basis for a simply connected reductive
group `G` of type `E₇` over an algebraically closed characteristic-two field `K`. -/
theorem exampleSpin_minuscule_e7
    {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} (red : G.Reductive)
    {F : G.Flag} {d : F.Data}
    {ht : HasType d typeE7} (sc : SimplyConnected ht) :
    ((2 * typeE7.N) * (2 ^ 5 * Nat.factorial 6) = 56 * (2 * typeE6.N) * Nat.factorial 6 ∧
      (typeE7.posRoots.filter (fun β => β 6 = 1)).card = 27) ∧
    IsMinuscule d (sc.omega 6) ∧
    (weylOrbit d (sc.omega 6)).card = 56 ∧
    (G.FirstExtq 1 = ⊥ ∧ G.Hq 1 = ⊥) ∧
    Module.finrank K ↥(d.nabla (sc.omega 6)) = 56 ∧
    Module.finrank K ↥(G.FirstExtq 3) = 56 ∧
    Module.finrank K ↥(G.Hq 3) = 56 ∧
    ((∃ v₀ : ↥(G.FirstExtq 3), v₀ ≠ 0 ∧
        ∀ t : TorusPoints K F.rank,
          G.extAction.act (F.T.τ t) v₀.val = (character ((2 : ℤ) • sc.omega 6) t : K) • v₀.val) ∧
     (∃ w₀ : ↥(G.Hq 3), w₀ ≠ 0 ∧
        ∀ t : TorusPoints K F.rank,
          G.cupAction.act (F.T.τ t) w₀.val = (character ((2 : ℤ) • sc.omega 6) t : K) • w₀.val) ∧
     (∀ (v₀ : ↥(G.FirstExtq 3)), v₀ ≠ 0 →
        (∀ t : TorusPoints K F.rank,
          G.extAction.act (F.T.τ t) v₀.val = (character ((2 : ℤ) • sc.omega 6) t : K) • v₀.val) →
        ∀ (rep : ↥(weylOrbit d (sc.omega 6)) → G.Point K),
          (∀ μ, ∃ w ∈ d.reflections, F.Implements (rep μ) w ∧ w (sc.omega 6) = μ.val) →
          ∃ b : Module.Basis ↥(weylOrbit d (sc.omega 6)) K ↥(G.FirstExtq 3),
            ∀ μ, b μ = e7Ext3Action red (rep μ) v₀) ∧
     (∀ (w₀ : ↥(G.Hq 3)), w₀ ≠ 0 →
        (∀ t : TorusPoints K F.rank,
          G.cupAction.act (F.T.τ t) w₀.val = (character ((2 : ℤ) • sc.omega 6) t : K) • w₀.val) →
        ∀ (rep : ↥(weylOrbit d (sc.omega 6)) → G.Point K),
          (∀ μ, ∃ w ∈ d.reflections, F.Implements (rep μ) w ∧ w (sc.omega 6) = μ.val) →
          ∃ b : Module.Basis ↥(weylOrbit d (sc.omega 6)) K ↥(G.Hq 3),
            ∀ μ, b μ = e7Cup3Action red (rep μ) w₀)) :=
  ⟨⟨e7_orbit_stabilizer_ratio.1, e7_lowering_27.2⟩,
   e7_isMinuscule red sc, (e7_weylOrbit_eq red sc).2,
   (e7_dim_56 red sc).1, (e7_nabla_dim_56 red sc).2.2.2,
   (e7_ext3_dim_56 red sc).2, (e7_cup3_dim_56 red sc).2,
   e7_weyl_translates_basis red sc⟩

/-- **Master Umbrella Theorem (`ex:eseven` + `ex:spin`):**
Over every algebraically closed characteristic-two field `K`, combines:
1. The general minuscule weight dimension theorem on every connected reductive group `G`
   (`Module.finrank K ↥(d.nabla λ) = (weylOrbit d λ).card`, with every orbit weight multiplicity `1`).
2. Unconditional `dim ∇(ω₇) = dim Ext³_{G₁}(k, k) = dim H³(G₁, k) = 56`, degree-1 vanishing,
   and the 56 Weyl translates basis for every simply connected reductive group `G` of type `E₇`.
3. The complete Example 10.8 (`ex:spin`) cocycle suite (`SL_{2m}` determinants, `D_{2m}`/`D₄`
   Pfaffians, `B_n`/`B_{4j+1}`/`B₃`/`B₄` Pfaffians, `E₇` 45-term cubic + 56 Weyl translates +
   Atamanova–Luzgarev `E₈` matching). -/
theorem exampleSpin (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    -- 1. General minuscule dimension theorem on any connected reductive group G
    (∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      {G : AffineGroup K A} (_red : G.Reductive) {F : G.Flag} (d : F.Data)
      {lam : F.P}, IsMinuscule d lam → d.nabla lam ≠ ⊥ →
        Module.Finite K ↥(d.nabla lam) ∧
        (∀ μ ∈ weylOrbit d lam, Module.finrank K ↥(weightSpace d lam μ) = 1) ∧
        Module.finrank K ↥(d.nabla lam) = (weylOrbit d lam).card) ∧
    -- 2. Unconditional E₇ dim = 56 and 56 Weyl translates basis
    (∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      {G : AffineGroup K A} (red : G.Reductive) {F : G.Flag} {d : F.Data}
      {ht : HasType d typeE7} (sc : SimplyConnected ht),
        (G.FirstExtq 1 = ⊥ ∧ G.Hq 1 = ⊥) ∧
        Module.finrank K ↥(d.nabla (sc.omega 6)) = 56 ∧
        Module.finrank K ↥(G.FirstExtq 3) = 56 ∧
        Module.finrank K ↥(G.Hq 3) = 56 ∧
        (∃ v₀ : ↥(G.FirstExtq 3), v₀ ≠ 0 ∧
          ∀ t : TorusPoints K F.rank,
            G.extAction.act (F.T.τ t) v₀.val = (character ((2 : ℤ) • sc.omega 6) t : K) • v₀.val) ∧
        (∀ (v₀ : ↥(G.FirstExtq 3)), v₀ ≠ 0 →
          (∀ t : TorusPoints K F.rank,
            G.extAction.act (F.T.τ t) v₀.val = (character ((2 : ℤ) • sc.omega 6) t : K) • v₀.val) →
          ∀ (rep : ↥(weylOrbit d (sc.omega 6)) → G.Point K),
            (∀ μ, ∃ w ∈ d.reflections, F.Implements (rep μ) w ∧ w (sc.omega 6) = μ.val) →
            ∃ b : Module.Basis ↥(weylOrbit d (sc.omega 6)) K ↥(G.FirstExtq 3),
              ∀ μ, b μ = e7Ext3Action red (rep μ) v₀)) ∧
    -- 3. Complete Example 10.8 (ex:spin) cocycle suite (SL_{2m}, D_{2m}, B_n, E₇ cubic, E₈ AL)
    ((∀ (m : ℕ) (hm : 1 ≤ m),
      (minPartSet (typeA (2 * m - 1)) (midWeightA m hm)).card = Nat.factorial m ∧
      partPoly (typeA (2 * m - 1)) K (minPartSet (typeA (2 * m - 1)) (midWeightA m hm)) =
        Matrix.det (lowerLeftMatrix K m hm) ∧
      chevDer (typeA (2 * m - 1)) K (Matrix.det (lowerLeftMatrix K m hm)) = 0 ∧
      cascadeEval (typeA (2 * m - 1)) K (Matrix.det (lowerLeftMatrix K m hm)) = 1) ∧
     (∀ (m : ℕ) (hm : 2 ≤ m),
      (minPartSet (typeD (2 * m) (by omega)) (spinWeightD m hm)).card = doubleFactorial (2 * m - 1) ∧
      partPoly (typeD (2 * m) (by omega)) K
          (minPartSet (typeD (2 * m) (by omega)) (spinWeightD m hm)) =
        pfaffian (pfaffianMatrixD K m hm) ∧
      chevDer (typeD (2 * m) (by omega)) K (pfaffian (pfaffianMatrixD K m hm)) = 0 ∧
      cascadeEval (typeD (2 * m) (by omega)) K (pfaffian (pfaffianMatrixD K m hm)) = 1) ∧
     (∀ (n : ℕ) (hn : 3 ≤ n),
      (minPartSet (typeB n) (spinWeightB n hn)).card = doubleFactorial (2 * halfB n - 1) ∧
      partPoly (typeB n) K (minPartSet (typeB n) (spinWeightB n hn)) =
        pfaffian (pfaffianMatrixB K n) ∧
      chevDer (typeB n) K (pfaffian (pfaffianMatrixB K n)) = 0 ∧
      cascadeEval (typeB n) K (pfaffian (pfaffianMatrixB K n)) = 1) ∧
     ((minPartSet typeE7 (unitVec 6)).card = 45 ∧
      chevDer typeE7 K (e7Cubic K) = 0 ∧
      cascadeEval typeE7 K (e7Cubic K) = 1 ∧
      (∀ idx : Fin 56,
        let v := weylWordEquiv typeE7 (e7BFSWord 60 idx.val) (twoLamVec typeE7 (unitVec 6))
        (signedTriplesE7 v).card = 45 ∧
        chevDer typeE7 K (signedPartPoly typeE7 K (signedTriplesE7 (-v))) = 0) ∧
      (typeE8.posRoots.filter (fun δ => δ 7 = 1)).card = 56 ∧
      alTarget (unitVec 7) = -twoLamVec typeE7 (unitVec 6))) :=
  ⟨fun {_ _ _ _ _} red _F d {_} hmin hne => isMinuscule_finrank_nabla d red hmin hne,
   fun {_ _ _ _ _} red {_ _ _} sc =>
     ⟨(e7_dim_56 red sc).1, (e7_nabla_dim_56 red sc).2.2.2,
      (e7_ext3_dim_56 red sc).2, (e7_cup3_dim_56 red sc).2,
      e7_ext3_highest_weight red sc, e7_ext3_weyl_translates_basis red sc⟩,
   fun m hm => ⟨typeA_mid_partSet_card m hm, (typeA_partPoly_eq_det K m hm).1,
     (typeA_det_cocycle K m hm).1, (typeA_det_cocycle K m hm).2.2.2⟩,
   fun m hm => ⟨typeD_spin_partSet_card m hm, (typeD_partPoly_eq_pfaffian K m hm).1,
     (typeD_pfaffian_cocycle K m hm).1, (typeD_pfaffian_cocycle K m hm).2.2.2⟩,
   fun n hn => ⟨typeB_spin_partSet_card n hn, (typeB_partPoly_eq_pfaffian K n hn).1,
     (typeB_pfaffian_cocycle K n hn).1, typeB_pfaffian_cascadeEval K n hn⟩,
   ⟨e7_minPartSet_card_45.2.1, (e7_cubic_cocycle K).1, (e7_cubic_cocycle K).2.2.2,
    fun idx => ⟨(e7_56_weyl_translates K idx).2.2.1, (e7_56_weyl_translates K idx).2.2.2.2.1⟩,
    e8_atamanova_luzgarev_matching.1, e8_atamanova_luzgarev_matching.2.1.2.1⟩⟩

end
end CharTwo.Spin
