import CharTwo.ExampleSp4Bigrading

/-!
# Proposition 10.9 (`prop:spfour`) and bigrading remark for `Sp₄` in characteristic two

This top-level module collects the complete formalization of Proposition 10.9
(`prop:spfour`) and its post-proof bigrading remark (`degrees.tex`, lines 466–587):

1. Over **every** characteristic-two field `K` (`propositionSp4_anyField`):
   - `Sp₄` is a noncommutative connected reductive affine group scheme representing
     `Sp₄(R) = {g ∈ Mat₄(R) | gᵀ J g = J}` over every commutative `K`-algebra `R`,
     satisfying Theorem A.
   - `Lie(Sp₄) ≃ sp₄(K) ≃ Sym₄(K)` (dimension 10) via `z ↦ Z = z J`, with
     restricted square `Z ↦ Z J Z`, polynomial differential `d(Z_{ij}) = (Z J Z)_{ij}`,
     and `d(Z_{ii}) = 0`.
   - The 4 degree-1 cocycles `v_i = Z_{ii}` and 6 degree-2 cocycles
     `p_{ij} = Z_{ii} Z_{jj} + Z_{ij}^2` satisfy `[p_{01}] = [p_{23}]` and all
     five Plücker relations `eq:spfour`.
   - The presentation algebra `B' K` is a free `K[s₀, s₁, s₂, s₄]`-module on
     cyclically nonadjacent pentagon monomials (diamond-lemma normal form),
     satisfying `B'_{s₀ s₁} ∩ B'_{s₄ s₂} = B'` inside `B'_{s₀ s₁ s₄ s₂}`.
   - The canonical presentation maps `B' K ≃ₐ[K] (group K).polyD.H ≃ₐ[K] (group K).H
     ≃ₐ[K] (group K).FirstExt` are graded `K`-algebra isomorphisms sending
     `vB i ↦ v_i` and `pB i j ↦ p_{ij}`, with `dim H¹ = 4` and `dim H² = 15`.
2. Over **every** algebraically closed characteristic-two field `K` (`propositionSp4`):
   - The rank-2 root datum `C₂` on `stdFlag` and `oppFlag` has cascade `{2ε₁, 2ε₂}`,
     `N = 4`, `r = 2`, `D = 6`, `η = ![1, 1]`, `2ρ = ![3, 1]`, degree `a + 2b`,
     and height `3a + 4b`.
   - For the cascade element `X = E₁₀ + E₃₂` (`Z_X = E₁₁ + E₃₃`), `J_X` is the
     smooth 4-parameter stabilizer of `(v_*, p_*) = (f₁ + f₂, f₁ ∧ f₂)` and equals
     the unipotent radical `(oppFlag K).Uminus` of the flag stabilizer Borel
     `(oppFlag K).minus = Stab(k v_* ⊂ L)`.
   - The orbit pullback identifies `B' K ≃ₐ[K] R_X = k[Sp₄]^{J_X}` and
     `B' K ≃ₐ[K] Untwist K (group K).H`.
   - Post-proof bigrading remark: right translation by `(oppFlag K).T` scales
     `v_i` by `-ω₁` and `p_{ij}` by `-ω₂`; in `Untwist K (group K).H`, the
     `(a, b)`-bidegree piece is `Sp₄(K)`-equivariantly isomorphic to
     `(oppData K).nabla (a • ω₁ + b • ω₂)` of height `3a + 4b` and degree `a + 2b`;
     in degree 2, `Untwist.sub (Hq 2) = untwistBidegPiece 2 0 ⊔ untwistBidegPiece 0 1`
     (disjoint), where the ten products `v_i v_j` span the `∇(2ω₁)` summand
     (height `6`, dimension `10`) and the five independent `p_{ij}` span the
     `∇(ω₂)` summand (height `4`, dimension `5`), giving total `dim H² = 15`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open AffineGroup CharTwo.Lattice

variable (K : Type) [Field K] [CharP K 2]

/-- Field-independent half of Proposition 10.9 (`prop:spfour`), valid over every
characteristic-two field `K`. -/
theorem propositionSp4_anyField :
    -- 1. Reductive affine group scheme Sp₄ and Theorem A
    (∃ x y : (group K).Point K, x * y ≠ y * x) ∧
    (group K).Reductive ∧
    (group K).EvaluationAndSymbols (reductive K).smooth ∧
    -- 2. Lie algebra sp₄ ≃ Sym₄, dim 10, restricted square Z ↦ Z J Z, differential d(Z) = Z J Z
    Module.finrank K (group K).lie = 10 ∧
    (∀ x : (group K).lie,
      (lieSymEquiv K ((group K).rsq x)).val =
        (lieSymEquiv K x).val * J K * (lieSymEquiv K x).val) ∧
    (∀ i j : Fin 4,
      (group K).polyD.d (Z K i j) = ∑ k : Fin 4, Z K i k * Z K (swap k) j) ∧
    (∀ i : Fin 4, (group K).polyD.d (Z K i i) = 0) ∧
    -- 3. Explicit cocycle relations in polyD.H
    (pCls K 0 1 = pCls K 2 3 ∧
     vCls K 0 * pCls K 1 2 + vCls K 1 * pCls K 0 2 + vCls K 2 * pCls K 0 1 = 0 ∧
     vCls K 0 * pCls K 1 3 + vCls K 1 * pCls K 0 3 + vCls K 3 * pCls K 0 1 = 0 ∧
     vCls K 0 * pCls K 2 3 + vCls K 2 * pCls K 0 3 + vCls K 3 * pCls K 0 2 = 0 ∧
     vCls K 1 * pCls K 2 3 + vCls K 2 * pCls K 1 3 + vCls K 3 * pCls K 1 2 = 0 ∧
     pCls K 0 1 * pCls K 2 3 + pCls K 0 2 * pCls K 1 3 + pCls K 0 3 * pCls K 1 2 = 0) ∧
    -- 4. Diamond-lemma normal form and extension lemma B'_{s₀s₁} ∩ B'_{s₄s₂} = B'
    (∀ x : Localization.Away (f01 K * f42 K),
      (∃ (a₁ : B' K) (m : ℕ), x * algebraMap (B' K) _ (f01 K ^ m) = algebraMap (B' K) _ a₁) →
      (∃ (a₂ : B' K) (k : ℕ), x * algebraMap (B' K) _ (f42 K ^ k) = algebraMap (B' K) _ a₂) →
      ∃ b : B' K, x = algebraMap (B' K) _ b) ∧
    -- 5. Graded presentation B' K ≃ₐ[K] polyD.H ≃ₐ[K] H ≃ₐ[K] FirstExt
    (∀ i : Fin 4, presentationH K (vB K i) = vH K i) ∧
    (∀ i j : Fin 4, presentationH K (pB K i j) = pH K i j) ∧
    (∀ i : Fin 4, presentationExt K (vB K i) = vExt K i) ∧
    (∀ i j : Fin 4, presentationExt K (pB K i j) = pExt K i j) ∧
    (∀ q x, x ∈ degPiece K q ↔ presentationH K x ∈ (group K).Hq q) ∧
    (∀ q x, x ∈ degPiece K q ↔ presentationExt K x ∈ (group K).FirstExtq q) ∧
    -- 6. Exact low-degree dimensions
    (Module.finrank K ((group K).Hq 1) = 4 ∧
     Module.finrank K ((group K).FirstExtq 1) = 4 ∧
     Module.finrank K ((group K).Hq 2) = 15 ∧
     Module.finrank K ((group K).FirstExtq 2) = 15) :=
  ⟨noncommutative K, reductive K, theoremA K,
   lie_dimension K, lieSym_rsq K, d_Z K, d_Z_diag K,
   ⟨pCls_01_eq_23 K, cubic_rel_012 K, cubic_rel_013 K, cubic_rel_023 K, cubic_rel_123 K,
    quartic_rel K⟩,
   extension_lemma_localization K,
   presentationH_vB K, presentationH_pB K, presentationExt_vB K, presentationExt_pB K,
   presentationH_mem_Hq K, presentationExt_mem_FirstExtq K,
   ⟨finrank_Hq_1 K, finrank_FirstExtq_1 K, finrank_Hq_2 K, finrank_FirstExtq_2 K⟩⟩

/-- Complete formalization of Proposition 10.9 (`prop:spfour`) and its post-proof
bigrading remark over an algebraically closed field `K` of characteristic two. -/
theorem propositionSp4 [IsAlgClosed K] :
    -- 1. Reductivity, root datum C₂, cascade {2ε₁, 2ε₂}, degree a + 2b, height 3a + 4b
    (group K).Reductive ∧
    (stdData K).roots = {α₁, α₂, α₁₂, α₂₁} ∧
    (stdData K).cascade = {α₂₁, α₂} ∧
    (stdData K).N = 4 ∧
    (stdData K).r = 2 ∧
    (stdData K).D = 6 ∧
    (stdData K).η = ![1, 1] ∧
    (stdData K).twiceRho = ![3, 1] ∧
    (∀ a b : ℕ, (oppData K).degree (a • ω₁ + b • ω₂) = (a : ℤ) + 2 * (b : ℤ)) ∧
    (∀ a b : ℕ, (oppData K).height (a • ω₁ + b • ω₂) = 3 * (a : ℤ) + 4 * (b : ℤ)) ∧
    -- 2. Flag stabilizer Borel, smooth stabilizer J_X = Stab(v_*, p_*) = (oppFlag K).Uminus
    (∀ g : (group K).Point K, g ∈ (oppFlag K).minus ↔ StabilizesFlag K (points K K g)) ∧
    (∀ g : (group K).Point K,
      g ∈ ((group K).coneAction (reductive K).smooth).stabilizer
          (coneEval (X_lie K) (X_rsq K)) ↔
        FixesPair K (points K K g)) ∧
    ((((group K).coneAction (reductive K).smooth).stabilizer
        (coneEval (X_lie K) (X_rsq K)) : Set ((group K).Point K)) =
      (oppFlag K).Uminus) ∧
    -- 3. Orbit pullback identity and untwisted / graded presentation isomorphisms
    (∀ b : B' K,
      ((group K).coneAction (reductive K).smooth).pullOrbit
          (coneEval (X_lie K) (X_rsq K)) ((group K).evalHFirst (reductive K).smooth)
          (Untwist.val (presentationUntwistH K b)) =
        (orbMap K b) ^ 2) ∧
    (∀ b : B' K,
      ((group K).coneAction (reductive K).smooth).orbitRoot
          (coneEval (X_lie K) (X_rsq K)) ((group K).evalHFirst (reductive K).smooth)
          (reductive K).smooth (presentationUntwistH K b) =
        orbMap K b) ∧
    (∀ i : Fin 4, presentationH K (vB K i) = vH K i ∧ presentationExt K (vB K i) = vExt K i) ∧
    (∀ i j : Fin 4, presentationH K (pB K i j) = pH K i j ∧ presentationExt K (pB K i j) = pExt K i j) ∧
    (∀ q x, x ∈ degPiece K q ↔ presentationH K x ∈ (group K).Hq q) ∧
    (∀ q x, x ∈ degPiece K q ↔ presentationExt K x ∈ (group K).FirstExtq q) ∧
    -- 4. Post-proof bigrading remark: right torus scaling, Sp₄-equivariant ∇(aω₁ + bω₂)
    (∀ g t i, (g * (oppFlag K).T.τ t).eval (orbV K i) = (character (-ω₁) t : K) * g.eval (orbV K i)) ∧
    (∀ g t i j, (g * (oppFlag K).T.τ t).eval (orbP K i j) = (character (-ω₂) t : K) * g.eval (orbP K i j)) ∧
    (∀ (a b : ℕ) (g : (group K).Point K) (u : untwistBidegPiece K a b),
      ∃ hu : ((group K).cupUntwist (reductive K).smooth).act g u.val ∈ untwistBidegPiece K a b,
        untwistBidegEquivNabla K a b ⟨((group K).cupUntwist (reductive K).smooth).act g u.val, hu⟩ =
          inducedAct (oppData K).weights (a • ω₁ + b • ω₂) g (untwistBidegEquivNabla K a b u)) ∧
    -- 5. Degree-2 bigrading: ∇(2ω₁) (height 6, dim 10, spanned by v_i v_j) ⊕ ∇(ω₂) (height 4, dim 5, spanned by p_{ij})
    (Untwist.sub ((group K).Hq 2) = untwistBidegPiece K 2 0 ⊔ untwistBidegPiece K 0 1 ∧
     Disjoint (untwistBidegPiece K 2 0) (untwistBidegPiece K 0 1) ∧
     (oppData K).height (2 • ω₁) = 6 ∧
     Module.finrank K ((oppData K).nabla (2 • ω₁)) = 10 ∧
     untwistBidegPiece K 2 0 =
       Submodule.span K
         {u : Untwist K (group K).H |
           ∃ i j : Fin 4, u = Untwist.of K (group K).H (vH K i * vH K j)} ∧
     (oppData K).height ω₂ = 4 ∧
     Module.finrank K ((oppData K).nabla ω₂) = 5 ∧
     untwistBidegPiece K 0 1 =
       Submodule.span K
         {Untwist.of K (group K).H (pH K 0 1), Untwist.of K (group K).H (pH K 0 2),
          Untwist.of K (group K).H (pH K 0 3), Untwist.of K (group K).H (pH K 1 2),
          Untwist.of K (group K).H (pH K 1 3)} ∧
     Module.finrank K ((group K).Hq 2) = 15 ∧
     Module.finrank K ((group K).FirstExtq 2) = 15) :=
  ⟨reductive K, rfl, rfl, stdData_N K, stdData_r K, stdData_D K, stdData_η K, stdData_twiceRho K,
   oppData_degree_comb K, oppData_height_comb K,
   mem_oppFlag_minus_iff K, mem_stabilizer_X_iff K, stabilizer_X_eq_oppFlag_Uminus K,
   pullOrbit_presUntwistH K, orbitRoot_presentationUntwistH K,
   fun i => ⟨presentationH_vB K i, presentationExt_vB K i⟩,
   fun i j => ⟨presentationH_pB K i j, presentationExt_pB K i j⟩,
   presentationH_mem_Hq K, presentationExt_mem_FirstExtq K,
   orbV_eval_right_oppTorus_pos K, orbP_eval_right_oppTorus_pos K,
   untwistBidegPiece_stable_and_equivariant K,
   ⟨untwist_Hq_2_eq_sup K, untwistBidegPiece_20_disjoint_01 K,
    oppData_height_2ω1 K, finrank_nabla_2ω1 K, untwistBidegPiece_20_eq_span_vv K,
    oppData_height_ω2 K, finrank_nabla_ω2 K, untwistBidegPiece_01_eq_span_p K,
    finrank_Hq_2 K, finrank_FirstExtq_2 K⟩⟩

end
end CharTwo.Sp4
