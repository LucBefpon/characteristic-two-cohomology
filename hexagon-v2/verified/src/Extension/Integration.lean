import Extension.Splitting
import Extension.WeylInvolutions
import CharTwo.ExamplePGL2ClassGroup
import CharTwo.SymbolSLCone
import CharTwo.VertexMatrixConeJets

/-!
# Integration of lines (`thm:exponential`)

This module formalizes Theorem `thm:exponential` ("Integration of lines",
`baseline/cohomology.tex` L322–342 and L2016–2078) on top of the unconditional
Theorem A splitting `Extension.Splitting.canonicalSplittingAlgClosed`:

1. **Canonical `G`-equivariant bijection `E = ψ⁻¹` (`expEquiv`), `eq:frob-line`, and Frobenius
   regularity** (unconditional over every algebraically closed characteristic-two field `K`):
   - `psiPoint red : {g : G.Point K // g ^ 2 = 1} → {v : G.lie // G.rsq v = 0}`,
   - `expPoint red : {v : G.lie // G.rsq v = 0} → {g : G.Point K // g ^ 2 = 1}`,
   - `expEquiv red : {v : G.lie // G.rsq v = 0} ≃ {g : G.Point K // g ^ 2 = 1}`,
   - `expPoint_pullback_eq_splitting`: pullback along `E⁻¹ = ψ` recovers the Theorem A splitting `φ`,
   - `frob_line_exp` and `frob_line_psi` (`eq:frob-line`), plus the ring-level Frobenius morphisms
     `frobExpRingHom : G.Involutions →+* G.Cone` and `frobPsiRingHom : G.Cone →+* G.Involutions`,
   - `expPoint_equivariant`, `psiPoint_one`, `expPoint_zero`, `stabilizer_expPoint_eq`, and
     `expPoint_central_in_stabilizer`.
2. **Functoriality of `E` and `ψ`** (unconditional over `[IsAlgClosed K]`):
   - `expPoint_commutes_iso`, `expPoint_commutes_centralIsogeny`, and `expPoint_commutes_levi`.
3. **Open-orbit line integration `E_X(t) = x̃(t)` and uniqueness via `lem:rigid`** (unconditional
   over `[IsAlgClosed K]`):
   - `expPoint_X_eq_yStar`: `E(X) = y_*`,
   - `expPoint_line_X`: `E(t • X) = cCorr.specialize t` for all `t : K`, proving additivity
     (`expPoint_line_X_add`), derivative `X`, injectivity for `X ≠ 0` (`expPoint_line_X_injective`),
     and centrality in `J_X` (`expPoint_line_X_central`),
   - `lem_rigid_at_X`: no nonzero `J_X`-fixed vector in `G.lie` has pure `η`-weight `-4`,
   - `expPoint_unique_on_open_orbit`: any `J_X`-fixed `η`-dilating involution curve with tangent
     `X` equals `cCorr` (the exact manuscript proof via minimal nonzero coefficient `v_j`, `j ≥ 2`,
     weight bound for `j ≥ 3`, and `lem:rigid` for `j = 2`).
4. **Mod-2 cascade-coroot obstruction (`thm:exponential`, `(3)/(1) ⇒ (4)` lattice core,
   unconditional)**:
   - Exports `coroot_indep_iff_orbitPsi_ker_bot`, `coroot_indep_forces_long_in_cascade`,
     `coroot_indep_forces_global_long_in_cascade`, and proves
     `coroot_indep_cascade_sum_ne_zero_mod2` (ruling out a central `μ₂` from the sum of cascade
     coroots) and `coroot_indep_no_long_weightNeg4`.
5. **Matrix exponential `x ↦ 1 + x` for `SL_m` and `Sp_{2n}`** (unconditional over EVERY
   characteristic-two field `K`):
   - `matrix_one_add_sq_one`, `matrix_one_add_det_one`, `matrix_trace_zero_of_sq_zero`,
     `matrix_one_add_add`, `matrix_one_add_conj`, `matrix_one_add_symplectic`,
     `matrix_one_add_commute_iff` (Condition (3)), `matrix_one_add_bijection_SL`, and
     `matrix_one_add_bijection_Sp`.
6. **Concrete rank-1 contrast `SL₂` vs `PGL₂`** (unconditional over EVERY char-2 field `K`):
   - `sl2_involutions_equiv_cone : (SL2.group K).Involutions ≃ₐ[K] (SL2.group K).Cone` (Condition (2)
     holds on `SL₂`),
   - `pgl2_involutions_not_iso_cone` (Condition (2) fails on `PGL₂`),
   - `pgl2_condition3_fails` (explicit witness `X = E_{21}`, `H = E_{12} ∈ ker(ad X)` in `pgl₂`
     with `Ad(1 + t X)(H) = H + t I + t² X ≢ H mod K·I` for all `t ≠ 0`).
7. **Packaged 4-way equivalence (`thm_exponential_four_way`)**:
   - Unconditional proofs of `(2) → (3)` (via scheme-theoretic stabilizers over the dual numbers
     `Trunc K 2`) and `(2) → (1)`,
   - Full 4-way equivalence `(1) ↔ (2) ↔ (3) ↔ (4)` under the explicit named `Prop` bridge
     `ExponentialClassificationBridge` isolating the Dynkin-diagram type `A/C` & simply-connected
     étale derived-cover classification.
-/

namespace CharTwo.Extension.Integration
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol CharTwo.Symbol.Jets
open CharTwo.Extension.RootWeights CharTwo.Extension.Rigidity
open CharTwo.Extension.FixedVector CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.Splitting CharTwo.Extension.WeylInvolutions
open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! ### Part 1: Canonical equivariant bijection `E = ψ⁻¹`, `eq:frob-line`, and Frobenius regularity -/

section CanonicalBijection

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A}

private theorem add_sq_char2_int {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [sq, mul_add, add_mul, add_mul, ← sq, ← sq, mul_comm b a,
    add_assoc, ← add_assoc (a * b), CharTwo.add_self_eq_zero, zero_add]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem conj_sq_one_int {g h : G.Point K} (hg : g ^ 2 = 1) : (h * g * h⁻¹) ^ 2 = 1 := by
  rw [sq]
  calc h * g * h⁻¹ * (h * g * h⁻¹) = h * g * (h⁻¹ * h) * g * h⁻¹ := by simp only [mul_assoc]
    _ = h * (g * g) * h⁻¹ := by rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [← sq, hg, mul_one, mul_inv_cancel]

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem rsq_smul_zero {v : G.lie} (hv : G.rsq v = 0) (t : K) :
    G.rsq (t • v) = 0 := by
  apply Subtype.ext
  change (t • v).val * (t • v).val = 0
  have h1 : (t • v).val = t • v.val := rfl
  rw [h1, smul_mul_smul_comm]
  have h2 : v.val * v.val = 0 := congrArg Subtype.val hv
  rw [h2, smul_zero]

private def invSqrt (Y : G.AlgebraAction G.Involutions) (α : Y.firstInvariants →ₐ[K] K)
    (b : G.Involutions) : K :=
  (square_roots K (α ⟨b ^ 2, Y.squares_le (Algebra.subset_adjoin ⟨b, rfl⟩)⟩)).choose

omit [Algebra.FiniteType K A] in
private theorem invSqrt_sq (Y : G.AlgebraAction G.Involutions) (α : Y.firstInvariants →ₐ[K] K)
    (b : G.Involutions) :
    (invSqrt Y α b) ^ 2 = α ⟨b ^ 2, Y.squares_le (Algebra.subset_adjoin ⟨b, rfl⟩)⟩ :=
  (square_roots K _).choose_spec

/-- Any `K`-algebra hom from `(G.involutionAction s).firstInvariants` to `K` (over
`[IsAlgClosed K]`) extends uniquely to `G.Involutions →ₐ[K] K` by taking square roots. -/
def extendFromInvolutionFirst (Y : G.AlgebraAction G.Involutions)
    (α : Y.firstInvariants →ₐ[K] K) : G.Involutions →ₐ[K] K where
  toFun := invSqrt Y α
  map_one' := by
    apply frobenius_inj K 2
    simp only [frobenius_def, invSqrt_sq]
    have h1 : (⟨(1 : G.Involutions) ^ 2, Y.squares_le (Algebra.subset_adjoin ⟨1, rfl⟩)⟩ :
        Y.firstInvariants) = 1 := Subtype.ext (one_pow 2)
    rw [h1, map_one, one_pow]
  map_mul' x y := by
    apply frobenius_inj K 2
    simp only [frobenius_def, mul_pow, invSqrt_sq]
    rw [← map_mul]
    congr 1
  map_zero' := by
    apply frobenius_inj K 2
    simp only [frobenius_def, invSqrt_sq]
    have h0 : (⟨(0 : G.Involutions) ^ 2, Y.squares_le (Algebra.subset_adjoin ⟨0, rfl⟩)⟩ :
        Y.firstInvariants) = 0 := Subtype.ext (zero_pow (by decide))
    rw [h0, map_zero, zero_pow (by decide)]
  map_add' x y := by
    apply frobenius_inj K 2
    simp only [frobenius_def, add_sq_char2_int, invSqrt_sq]
    rw [← map_add]
    congr 1
    apply Subtype.ext
    change (x + y) ^ 2 = x ^ 2 + y ^ 2
    rw [sq, mul_add, add_mul, add_mul, ← sq, ← sq, mul_comm y x, add_assoc, ← add_assoc (x * y),
      show x * y + x * y = (1 + 1 : K) • (x * y) by rw [add_smul, one_smul],
      CharTwo.add_self_eq_zero, zero_smul, zero_add]
  commutes' c := by
    apply frobenius_inj K 2
    simp only [frobenius_def, invSqrt_sq]
    have hc : (⟨(algebraMap K G.Involutions c) ^ 2,
          Y.squares_le (Algebra.subset_adjoin ⟨algebraMap K G.Involutions c, rfl⟩)⟩ :
          Y.firstInvariants) =
        algebraMap K Y.firstInvariants (c ^ 2) :=
      Subtype.ext (map_pow (algebraMap K G.Involutions) c 2).symm
    rw [hc, AlgHom.commutes]
    rfl

omit [Algebra.FiniteType K A] in
theorem extendFromInvolutionFirst_apply (Y : G.AlgebraAction G.Involutions)
    (α : Y.firstInvariants →ₐ[K] K) (b : Y.firstInvariants) :
    extendFromInvolutionFirst Y α b.val = α b := by
  apply frobenius_inj K 2
  simp only [frobenius_def]
  change (invSqrt Y α b.val) ^ 2 = (α b) ^ 2
  rw [invSqrt_sq, ← map_pow]
  rfl

/-- The canonical equivariant point map `ψ : I(K) → N(K)` induced by the Theorem A splitting
`canonicalSplittingAlgClosed red`. -/
def psiPoint (red : G.Reductive) (g : {g : G.Point K // g ^ 2 = 1}) :
    {v : G.lie // G.rsq v = 0} :=
  conePointOfSplitting red (canonicalSplittingAlgClosed red) g.1 g.2

/-- The canonical equivariant point map `E = ψ⁻¹ : N(K) → I(K)` (`thm:exponential`) induced by
the inverse Theorem A splitting `(canonicalSplittingAlgClosed red).symm`. -/
def expPoint (red : G.Reductive) (x : {v : G.lie // G.rsq v = 0}) :
    {g : G.Point K // g ^ 2 = 1} :=
  G.involutionPoints (R := K)
    (extendFromInvolutionFirst (G.involutionAction red.smooth)
      ((((coneEval x.1 x.2).comp (G.coneAction red.smooth).firstInvariants.val).comp
        (red.extEvaluation.toAlgHom.comp (canonicalSplittingAlgClosed red).symm.toAlgHom)).comp
        red.tateEvaluation.symm.toAlgHom))

theorem involutionEval_expPoint (red : G.Reductive) (x : {v : G.lie // G.rsq v = 0}) :
    involutionEval (expPoint red x).1 (expPoint red x).2 =
      extendFromInvolutionFirst (G.involutionAction red.smooth)
        ((((coneEval x.1 x.2).comp (G.coneAction red.smooth).firstInvariants.val).comp
          (red.extEvaluation.toAlgHom.comp (canonicalSplittingAlgClosed red).symm.toAlgHom)).comp
          red.tateEvaluation.symm.toAlgHom) :=
  (G.involutionPoints (R := K)).symm_apply_apply _

theorem expPoint_eval (red : G.Reductive) (x : {v : G.lie // G.rsq v = 0}) (t : G.T) :
    involutionEval (expPoint red x).1 (expPoint red x).2 (red.tateEvaluation t).val =
      coneEval x.1 x.2 (red.extEvaluation ((canonicalSplittingAlgClosed red).symm t)).val := by
  rw [involutionEval_expPoint, extendFromInvolutionFirst_apply]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    Subalgebra.coe_val]

/-- **Pullback along `E⁻¹ = ψ` induces the Theorem A splitting `φ`** (`thm:exponential`). -/
theorem expPoint_pullback_eq_splitting (red : G.Reductive) (x : {v : G.lie // G.rsq v = 0})
    (a : G.FirstExt) :
    involutionEval (expPoint red x).1 (expPoint red x).2
        (red.tateEvaluation (canonicalSplittingAlgClosed red a)).val =
      coneEval x.1 x.2 (red.extEvaluation a).val := by
  rw [expPoint_eval, AlgEquiv.symm_apply_apply]

theorem psiPoint_eval (red : G.Reductive) (g : {g : G.Point K // g ^ 2 = 1}) (a : G.FirstExt) :
    coneEval (psiPoint red g).1 (psiPoint red g).2 (red.extEvaluation a).val =
      involutionEval g.1 g.2 (red.tateEvaluation (canonicalSplittingAlgClosed red a)).val :=
  conePointOfSplitting_eval red (canonicalSplittingAlgClosed red) g.1 g.2 a

/-- **Canonical bijection `E : N(K) ≃ I(K)` with inverse `ψ`** (`thm:exponential`,
unconditional over every algebraically closed characteristic-two field `K`). -/
def expEquiv (red : G.Reductive) :
    {v : G.lie // G.rsq v = 0} ≃ {g : G.Point K // g ^ 2 = 1} where
  toFun := expPoint red
  invFun := psiPoint red
  left_inv x := by
    have hcone : coneEval (psiPoint red (expPoint red x)).1 (psiPoint red (expPoint red x)).2 =
        coneEval x.1 x.2 := by
      apply AlgHom.ext; intro c
      apply frobenius_inj K 2
      simp only [frobenius_def, ← map_pow]
      have hc2 : c ^ 2 ∈ (G.coneAction red.smooth).firstInvariants :=
        (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨c, rfl⟩)
      obtain ⟨a, ha⟩ := red.extEvaluation.surjective ⟨c ^ 2, hc2⟩
      have hce : c ^ 2 = (red.extEvaluation a).val := (congrArg Subtype.val ha).symm
      rw [hce, psiPoint_eval, expPoint_pullback_eq_splitting]
    apply Subtype.ext
    have hv := congrArg (fun p : G.Cone →ₐ[K] K => (G.conePoints (R := K) p).val) hcone
    have hv1 : (G.conePoints (R := K) (coneEval (psiPoint red (expPoint red x)).1
        (psiPoint red (expPoint red x)).2)).val = (psiPoint red (expPoint red x)).1.val.lin :=
      coneEval_vector (psiPoint red (expPoint red x)).1 (psiPoint red (expPoint red x)).2
    have hv2 : (G.conePoints (R := K) (coneEval x.1 x.2)).val = x.1.val.lin :=
      coneEval_vector x.1 x.2
    exact Subtype.ext (Dual.ext (LinearMap.congr_fun (hv1.symm.trans (hv.trans hv2))))
  right_inv g := by
    apply (G.involutionPoints (R := K)).symm.injective
    change involutionEval (expPoint red (psiPoint red g)).1 (expPoint red (psiPoint red g)).2 =
      involutionEval g.1 g.2
    apply AlgHom.ext; intro b
    apply frobenius_inj K 2
    simp only [frobenius_def, ← map_pow]
    have hb2 : b ^ 2 ∈ (G.involutionAction red.smooth).firstInvariants :=
      (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨b, rfl⟩)
    obtain ⟨t, ht⟩ := red.tateEvaluation.surjective ⟨b ^ 2, hb2⟩
    have hbe : b ^ 2 = (red.tateEvaluation t).val := (congrArg Subtype.val ht).symm
    rw [hbe, expPoint_eval, psiPoint_eval, AlgEquiv.apply_symm_apply]

theorem psiPoint_expPoint (red : G.Reductive) (x : {v : G.lie // G.rsq v = 0}) :
    psiPoint red (expPoint red x) = x :=
  (expEquiv red).left_inv x

theorem expPoint_psiPoint (red : G.Reductive) (g : {g : G.Point K // g ^ 2 = 1}) :
    expPoint red (psiPoint red g) = g :=
  (expEquiv red).right_inv g

/-- **Equation `eq:frob-line` (`baseline/cohomology.tex` L2019–2021)**:
for every `b ∈ k[I]` and `t ∈ T_G` representing `b²`, `b(E(x))² = φ⁻¹(b²)(x)`. -/
theorem frob_line_exp (red : G.Reductive) (x : {v : G.lie // G.rsq v = 0})
    (b : G.Involutions) (t : G.T) (ht : (red.tateEvaluation t).val = b ^ 2) :
    (involutionEval (expPoint red x).1 (expPoint red x).2 b) ^ 2 =
      coneEval x.1 x.2 (red.extEvaluation ((canonicalSplittingAlgClosed red).symm t)).val := by
  rw [← map_pow, ← ht, expPoint_eval]

/-- **Reverse Frobenius formula (`baseline/cohomology.tex` L2022)**:
for every `c ∈ k[N]` and `a ∈ H_G` representing `c²`, `c(ψ(g))² = φ(c²)(g)`. -/
theorem frob_line_psi (red : G.Reductive) (g : {g : G.Point K // g ^ 2 = 1})
    (c : G.Cone) (a : G.FirstExt) (ha : (red.extEvaluation a).val = c ^ 2) :
    (coneEval (psiPoint red g).1 (psiPoint red g).2 c) ^ 2 =
      involutionEval g.1 g.2 (red.tateEvaluation (canonicalSplittingAlgClosed red a)).val := by
  rw [← map_pow, ← ha, psiPoint_eval]

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem charP_involutions : CharP G.Involutions 2 := by
  let : Nontrivial G.Involutions :=
    (involutionEval (1 : G.Point K) (one_pow 2)).toRingHom.domain_nontrivial
  exact CharP.of_ringHom_of_ne_zero (algebraMap K G.Involutions) 2 (by decide)

omit [IsAlgClosed K] in
private theorem charP_cone : CharP G.Cone 2 := by
  let : Nontrivial G.Cone :=
    (coneEval (0 : G.lie) (G.local_rsq_zero)).toRingHom.domain_nontrivial
  exact CharP.of_ringHom_of_ne_zero (algebraMap K G.Cone) 2 (by decide)

/-- Ring-level Frobenius-regular morphism `k[I] →+* k[N]` realizing `E` composed with Frobenius
(`baseline/cohomology.tex` L340–341 & L2022): `b ↦ φ⁻¹(b²)`. -/
def frobExpRingHom (red : G.Reductive) : G.Involutions →+* G.Cone where
  toFun b :=
    (red.extEvaluation ((canonicalSplittingAlgClosed red).symm
      (red.tateEvaluation.symm ⟨b ^ 2,
        (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨b, rfl⟩)⟩))).val
  map_one' := by
    have h1 : (⟨(1 : G.Involutions) ^ 2,
        (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨1, rfl⟩)⟩ :
        (G.involutionAction red.smooth).firstInvariants) = 1 := Subtype.ext (one_pow 2)
    rw [h1, map_one, map_one, map_one]; rfl
  map_mul' x y := by
    have hm : (⟨(x * y) ^ 2,
        (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨x * y, rfl⟩)⟩ :
        (G.involutionAction red.smooth).firstInvariants) =
      ⟨x ^ 2, (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨x, rfl⟩)⟩ *
      ⟨y ^ 2, (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨y, rfl⟩)⟩ :=
      Subtype.ext (mul_pow x y 2)
    rw [hm, map_mul, map_mul, map_mul]; rfl
  map_zero' := by
    have h0 : (⟨(0 : G.Involutions) ^ 2,
        (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨0, rfl⟩)⟩ :
        (G.involutionAction red.smooth).firstInvariants) = 0 := Subtype.ext (zero_pow (by decide))
    rw [h0, map_zero, map_zero, map_zero]; rfl
  map_add' x y := by
    have : CharP G.Involutions 2 := charP_involutions (G := G)
    have ha : (⟨(x + y) ^ 2,
        (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨x + y, rfl⟩)⟩ :
        (G.involutionAction red.smooth).firstInvariants) =
      ⟨x ^ 2, (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨x, rfl⟩)⟩ +
      ⟨y ^ 2, (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨y, rfl⟩)⟩ :=
      Subtype.ext (add_sq_char2_int x y)
    rw [ha, map_add, map_add, map_add]; rfl

/-- Ring-level Frobenius-regular morphism `k[N] →+* k[I]` realizing `ψ = E⁻¹` composed with
Frobenius (`baseline/cohomology.tex` L340–341 & L2022): `c ↦ φ(c²)`. -/
def frobPsiRingHom (red : G.Reductive) : G.Cone →+* G.Involutions where
  toFun c :=
    (red.tateEvaluation (canonicalSplittingAlgClosed red
      (red.extEvaluation.symm ⟨c ^ 2,
        (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨c, rfl⟩)⟩))).val
  map_one' := by
    have h1 : (⟨(1 : G.Cone) ^ 2,
        (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨1, rfl⟩)⟩ :
        (G.coneAction red.smooth).firstInvariants) = 1 := Subtype.ext (one_pow 2)
    rw [h1, map_one, map_one, map_one]; rfl
  map_mul' x y := by
    have hm : (⟨(x * y) ^ 2,
        (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨x * y, rfl⟩)⟩ :
        (G.coneAction red.smooth).firstInvariants) =
      ⟨x ^ 2, (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨x, rfl⟩)⟩ *
      ⟨y ^ 2, (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨y, rfl⟩)⟩ :=
      Subtype.ext (mul_pow x y 2)
    rw [hm, map_mul, map_mul, map_mul]; rfl
  map_zero' := by
    have h0 : (⟨(0 : G.Cone) ^ 2,
        (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨0, rfl⟩)⟩ :
        (G.coneAction red.smooth).firstInvariants) = 0 := Subtype.ext (zero_pow (by decide))
    rw [h0, map_zero, map_zero, map_zero]; rfl
  map_add' x y := by
    have : CharP G.Cone 2 := charP_cone (G := G)
    have ha : (⟨(x + y) ^ 2,
        (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨x + y, rfl⟩)⟩ :
        (G.coneAction red.smooth).firstInvariants) =
      ⟨x ^ 2, (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨x, rfl⟩)⟩ +
      ⟨y ^ 2, (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨y, rfl⟩)⟩ :=
      Subtype.ext (add_sq_char2_int x y)
    rw [ha, map_add, map_add, map_add]; rfl

theorem frobExpRingHom_eval (red : G.Reductive) (x : {v : G.lie // G.rsq v = 0})
    (b : G.Involutions) :
    coneEval x.1 x.2 (frobExpRingHom red b) =
      (involutionEval (expPoint red x).1 (expPoint red x).2 b) ^ 2 := by
  symm
  apply frob_line_exp red x b
  exact congrArg Subtype.val (red.tateEvaluation.apply_symm_apply _)

theorem frobPsiRingHom_eval (red : G.Reductive) (g : {g : G.Point K // g ^ 2 = 1})
    (c : G.Cone) :
    involutionEval g.1 g.2 (frobPsiRingHom red c) =
      (coneEval (psiPoint red g).1 (psiPoint red g).2 c) ^ 2 := by
  symm
  apply frob_line_psi red g c
  exact congrArg Subtype.val (red.extEvaluation.apply_symm_apply _)

theorem frobExpRingHom_comp_frobPsiRingHom (red : G.Reductive) (c : G.Cone) :
    frobExpRingHom red (frobPsiRingHom red c) = c ^ 4 := by
  set y := red.tateEvaluation (canonicalSplittingAlgClosed red
    (red.extEvaluation.symm ⟨c ^ 2,
      (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨c, rfl⟩)⟩))
  change (red.extEvaluation ((canonicalSplittingAlgClosed red).symm
    (red.tateEvaluation.symm ⟨y.val ^ 2,
      (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨y.val, rfl⟩)⟩))).val =
    c ^ 4
  have hsq : (⟨y.val ^ 2,
      (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨y.val, rfl⟩)⟩ :
      (G.involutionAction red.smooth).firstInvariants) = y ^ 2 := Subtype.ext rfl
  rw [hsq, map_pow, AlgEquiv.symm_apply_apply, map_pow, AlgEquiv.symm_apply_apply, map_pow]
  have hval : (red.extEvaluation (red.extEvaluation.symm ⟨c ^ 2,
      (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨c, rfl⟩)⟩)).val = c ^ 2 :=
    congrArg Subtype.val (red.extEvaluation.apply_symm_apply _)
  change ((red.extEvaluation _).val) ^ 2 = c ^ 4
  rw [hval, ← pow_mul]

theorem frobPsiRingHom_comp_frobExpRingHom (red : G.Reductive) (b : G.Involutions) :
    frobPsiRingHom red (frobExpRingHom red b) = b ^ 4 := by
  set y := red.extEvaluation ((canonicalSplittingAlgClosed red).symm
    (red.tateEvaluation.symm ⟨b ^ 2,
      (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨b, rfl⟩)⟩))
  change (red.tateEvaluation (canonicalSplittingAlgClosed red
    (red.extEvaluation.symm ⟨y.val ^ 2,
      (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨y.val, rfl⟩)⟩))).val =
    b ^ 4
  have hsq : (⟨y.val ^ 2,
      (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨y.val, rfl⟩)⟩ :
      (G.coneAction red.smooth).firstInvariants) = y ^ 2 := Subtype.ext rfl
  rw [hsq, map_pow, AlgEquiv.symm_apply_apply, map_pow, AlgEquiv.apply_symm_apply, map_pow]
  have hval : (red.tateEvaluation (red.tateEvaluation.symm ⟨b ^ 2,
      (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨b, rfl⟩)⟩)).val = b ^ 2 :=
    congrArg Subtype.val (red.tateEvaluation.apply_symm_apply _)
  change ((red.tateEvaluation _).val) ^ 2 = b ^ 4
  rw [hval, ← pow_mul]

/-- **`G(K)`-equivariance of `E`** (`thm:exponential`): `E(Ad(h) x) = h E(x) h⁻¹`. -/
theorem expPoint_equivariant (red : G.Reductive) (h : G.Point K)
    (x : {v : G.lie // G.rsq v = 0}) :
    (expPoint red ⟨localAd h x.1, by rw [localAd_sq, x.2, map_zero]⟩).1 =
      h * (expPoint red x).1 * h⁻¹ := by
  have heq : expPoint red ⟨localAd h x.1, by rw [localAd_sq, x.2, map_zero]⟩ =
      ⟨h * (expPoint red x).1 * h⁻¹, conj_sq_one_int (expPoint red x).2⟩ := by
    apply (expEquiv red).symm.injective
    change psiPoint red (expPoint red ⟨localAd h x.1, _⟩) =
      psiPoint red ⟨h * (expPoint red x).1 * h⁻¹, conj_sq_one_int (expPoint red x).2⟩
    rw [psiPoint_expPoint]
    apply Subtype.ext
    change localAd h x.1 =
      (conePointOfSplitting red (canonicalSplittingAlgClosed red)
        (h * (expPoint red x).1 * h⁻¹) (conj_sq_one_int (expPoint red x).2)).1
    rw [conePointOfSplitting_equivariant red (canonicalSplittingAlgClosed_spec red).equivariant
      h (expPoint red x).1 (expPoint red x).2]
    change localAd h x.1 = localAd h (psiPoint red (expPoint red x)).1
    rw [psiPoint_expPoint]
  exact congrArg Subtype.val heq

/-- `ψ(1) = 0`. -/
theorem psiPoint_one (red : G.Reductive) :
    (psiPoint red ⟨1, one_pow 2⟩).1 = 0 := by
  set v := (psiPoint red ⟨1, one_pow 2⟩).1
  set hv := (psiPoint red ⟨1, one_pow 2⟩).2
  apply G.lieBasis.ext_elem
  intro i
  rw [map_zero, Finsupp.zero_apply, ← G.coordLift_apply]
  apply frobenius_inj K 2
  simp only [frobenius_def, zero_pow (by decide : 2 ≠ 0)]
  let a_i : G.FirstExt := G.extComparison.symm (Vertex.squareClass G.polyD i)
  have ha_deg : a_i ∈ G.FirstExtq 2 := by
    have hsq_deg : Vertex.squareClass G.polyD i ∈
        G.polyD.piece (MvPolynomial.homogeneousSubmodule G.Index K 2) := by
      refine ⟨⟨MvPolynomial.X i ^ 2, by rw [pow_two]; exact Vertex.d_square G.polyD _⟩, ?_, rfl⟩
      change MvPolynomial.X i ^ 2 ∈ MvPolynomial.homogeneousSubmodule G.Index K 2
      rw [sq]
      exact MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_X K i)
        (MvPolynomial.isHomogeneous_X K i)
    have ha_bar : a_i = G.barExt (G.comparison.symm (Vertex.squareClass G.polyD i)) := by
      apply G.extComparison.injective
      simp only [a_i, AffineGroup.extComparison, AlgEquiv.trans_apply,
        AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
    rw [ha_bar, G.barExt_mem_iff, ← G.comparison_mem_iff, AlgEquiv.apply_symm_apply]
    exact hsq_deg
  have hF2 : canonicalSplittingAlgClosed red a_i ∈ G.F 2 :=
    (canonicalSplittingAlgClosed_spec red).mem_F ha_deg
  obtain ⟨b, hb_pow, hb_cls⟩ := Symbol.mem_F.mp hF2
  have hb_m : b.val ∈ G.m := by
    have hle : G.m ^ 2 ≤ G.m := by
      rw [pow_two]; exact Ideal.mul_le_left
    exact hle hb_pow
  have h1 : (v.val.lin (G.coordLift i)) ^ 2 =
      coneEval v hv (red.extEvaluation a_i).val := by
    have h3 : (red.extEvaluation a_i).val = G.polyD.restrict (MvPolynomial.X i ^ 2) :=
      red.extEvaluation_cycle ⟨MvPolynomial.X i ^ 2, by rw [pow_two]; exact Vertex.d_square G.polyD _⟩
    rw [h3, coneEval_poly, map_pow]
    congr 1
    rw [Restricted.atVector_X]
    exact G.coordLift_apply v i
  rw [h1, psiPoint_eval, ← hb_cls, red.tateEvaluation_fixed b, involutionEval_restrict,
    Point.one_eval, Algebra.algebraMap_self_apply]
  exact (G.mem_m b.val).mp hb_m

/-- `E(0) = 1`. -/
theorem expPoint_zero (red : G.Reductive) :
    (expPoint red ⟨0, G.local_rsq_zero⟩).1 = 1 := by
  have h : expPoint red ⟨0, G.local_rsq_zero⟩ = ⟨1, one_pow 2⟩ := by
    apply (expEquiv red).symm.injective
    change psiPoint red (expPoint red ⟨0, G.local_rsq_zero⟩) = psiPoint red ⟨1, one_pow 2⟩
    rw [psiPoint_expPoint]
    exact Subtype.ext (psiPoint_one red).symm
  exact congrArg Subtype.val h

/-- **Exact point-stabilizer equality `J_{E(x)} = J_x`** (`baseline/cohomology.tex` L2031). -/
theorem stabilizer_expPoint_eq (red : G.Reductive) (x : {v : G.lie // G.rsq v = 0})
    (h : G.Point K) :
    h * (expPoint red x).1 * h⁻¹ = (expPoint red x).1 ↔ localAd h x.1 = x.1 := by
  constructor
  · intro hh
    have h1 : expPoint red ⟨localAd h x.1, by rw [localAd_sq, x.2, map_zero]⟩ = expPoint red x :=
      Subtype.ext ((expPoint_equivariant red h x).trans hh)
    exact congrArg Subtype.val ((expEquiv red).injective h1)
  · intro hx
    rw [← expPoint_equivariant red h x]
    have hsub : (⟨localAd h x.1, by rw [localAd_sq, x.2, map_zero]⟩ : {v : G.lie // G.rsq v = 0}) = x :=
      Subtype.ext hx
    rw [hsub]

/-- `E(x)` is central in `J_x` (`baseline/cohomology.tex` L2031–2032). -/
theorem expPoint_central_in_stabilizer (red : G.Reductive) (x : {v : G.lie // G.rsq v = 0})
    {h : G.Point K} (hh : localAd h x.1 = x.1) :
    h * (expPoint red x).1 = (expPoint red x).1 * h := by
  have hc := (stabilizer_expPoint_eq red x h).mpr hh
  calc h * (expPoint red x).1 = (h * (expPoint red x).1 * h⁻¹) * h := by
        rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = (expPoint red x).1 * h := by rw [hc]

end CanonicalBijection

/-! ### Part 2: Functoriality of `E` and `ψ` (Isomorphisms, Central Isogenies, Levi Subgroups) -/

section Functoriality

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

omit [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
private theorem tangent_rsq_zero (ι : L.Hom G) {v : L.lie} (hv : L.rsq v = 0) :
    G.rsq (ι.tangent v) = 0 :=
  (ι.tangent_sq v).symm.trans (by change ι.tangent (L.rsq v) = 0; rw [hv, map_zero])

/-- Whenever a homomorphism `ι : L.Hom G` commutes with the canonical Theorem A splittings,
it commutes with `ψ` on all involutions `g ∈ I_L(K)`. -/
theorem psiPoint_commutes_of_splitting_commutes (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G)
    (hcomm : ∀ a : G.FirstExt,
      ι.pullT (canonicalSplittingAlgClosed redG a) =
        canonicalSplittingAlgClosed redL (ι.pullExt a))
    (g : {g : L.Point K // g ^ 2 = 1}) :
    (psiPoint redG ⟨ι.point g.1, by rw [← map_pow, g.2, map_one]⟩).1 =
      ι.tangent (psiPoint redL g).1 := by
  set vG := (psiPoint redG ⟨ι.point g.1, by rw [← map_pow, g.2, map_one]⟩).1
  set hvG := (psiPoint redG ⟨ι.point g.1, by rw [← map_pow, g.2, map_one]⟩).2
  set vL := (psiPoint redL g).1
  set hvL := (psiPoint redL g).2
  have hvLt : G.rsq (ι.tangent vL) = 0 := tangent_rsq_zero ι hvL
  suffices hcone : coneEval vG hvG = coneEval (ι.tangent vL) hvLt by
    have hv := congrArg (fun p : G.Cone →ₐ[K] K => (G.conePoints (R := K) p).val) hcone
    have hv1 : (G.conePoints (R := K) (coneEval vG hvG)).val = vG.val.lin := coneEval_vector vG hvG
    have hv2 : (G.conePoints (R := K) (coneEval (ι.tangent vL) hvLt)).val =
        (ι.tangent vL).val.lin := coneEval_vector (ι.tangent vL) hvLt
    exact Subtype.ext (Dual.ext (LinearMap.congr_fun (hv1.symm.trans (hv.trans hv2))))
  apply AlgHom.ext; intro c
  apply frobenius_inj K 2
  simp only [frobenius_def, ← map_pow]
  have hc2 : c ^ 2 ∈ (G.coneAction redG.smooth).firstInvariants :=
    (G.coneAction redG.smooth).squares_le (Algebra.subset_adjoin ⟨c, rfl⟩)
  obtain ⟨a, ha⟩ := redG.extEvaluation.surjective ⟨c ^ 2, hc2⟩
  have hce : c ^ 2 = (redG.extEvaluation a).val := (congrArg Subtype.val ha).symm
  rw [hce, psiPoint_eval]
  -- Evaluate LHS via `tateEvaluation_natural` and `hcomm`.
  have hinv : involutionEval (ι.point g.1) (by rw [← map_pow, g.2, map_one])
        (redG.tateEvaluation (canonicalSplittingAlgClosed redG a)).val =
      involutionEval g.1 g.2
        (redL.tateEvaluation (ι.pullT (canonicalSplittingAlgClosed redG a))).val := by
    rw [redL.tateEvaluation_natural redG ι (canonicalSplittingAlgClosed redG a)]
    obtain ⟨b, hb⟩ := Inversion.restrict_surjective G.σ
      (redG.tateEvaluation (canonicalSplittingAlgClosed redG a)).val
    have hpullI : (ι.pullIFirst redL.smooth redG.smooth
        (redG.tateEvaluation (canonicalSplittingAlgClosed redG a))).val =
        ι.pullI (redG.tateEvaluation (canonicalSplittingAlgClosed redG a)).val := rfl
    rw [hpullI, ← hb, Hom.pullI_restrict, involutionEval_restrict, involutionEval_restrict,
      Hom.point_eval]
  rw [hinv, hcomm a, ← psiPoint_eval redL g (ι.pullExt a), redL.extEvaluation_natural redG ι a]
  obtain ⟨qpoly, hq⟩ := G.polyD.restrict_surjective (redG.extEvaluation a).val
  have hpullN : (ι.pullNFirst redL.smooth redG.smooth (redG.extEvaluation a)).val =
      ι.pullN (redG.extEvaluation a).val := rfl
  rw [hpullN, ← hq, Hom.pullN_restrict, coneEval_poly, coneEval_poly]
  exact L.model.law.pull_eval G.model.law ι.tangent vL qpoly

/-- Whenever a homomorphism `ι : L.Hom G` commutes with the canonical Theorem A splittings,
it commutes with `E` on all restricted-nullcone points `x ∈ N_L(K)`. -/
theorem expPoint_commutes_of_splitting_commutes (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G)
    (hcomm : ∀ a : G.FirstExt,
      ι.pullT (canonicalSplittingAlgClosed redG a) =
        canonicalSplittingAlgClosed redL (ι.pullExt a))
    (x : {v : L.lie // L.rsq v = 0}) :
    (expPoint redG ⟨ι.tangent x.1, tangent_rsq_zero ι x.2⟩).1 =
      ι.point (expPoint redL x).1 := by
  have heq : expPoint redG ⟨ι.tangent x.1, tangent_rsq_zero ι x.2⟩ =
      ⟨ι.point (expPoint redL x).1, by rw [← map_pow, (expPoint redL x).2, map_one]⟩ := by
    apply (expEquiv redG).symm.injective
    change psiPoint redG (expPoint redG ⟨ι.tangent x.1, tangent_rsq_zero ι x.2⟩) =
      psiPoint redG ⟨ι.point (expPoint redL x).1, _⟩
    rw [psiPoint_expPoint]
    apply Subtype.ext
    rw [psiPoint_commutes_of_splitting_commutes redL redG ι hcomm (expPoint redL x)]
    change ι.tangent x.1 = ι.tangent (psiPoint redL (expPoint redL x)).1
    rw [psiPoint_expPoint]
  exact congrArg Subtype.val heq

/-- Compatibility of `E` with group isomorphisms. -/
theorem expPoint_commutes_iso (redL : L.Reductive) (redG : G.Reductive)
    (f : L.Hom G) (g : G.Hom L)
    (hfg : ∀ b : B, g.pull (f.pull b) = b) (hgf : ∀ a : A, f.pull (g.pull a) = a)
    (x : {v : L.lie // L.rsq v = 0}) :
    (expPoint redG ⟨f.tangent x.1, tangent_rsq_zero f x.2⟩).1 =
      f.point (expPoint redL x).1 :=
  expPoint_commutes_of_splitting_commutes redL redG f
    (fun a => splitting_commutes_iso redL redG f g hfg hgf
      (canonicalSplittingAlgClosed_spec redL) (canonicalSplittingAlgClosed_spec redG) a) x

/-- Compatibility of `E` with central isogenies. -/
theorem expPoint_commutes_centralIsogeny (redL : L.Reductive) (redG : G.Reductive)
    {π : L.Hom G} (hπ : CentralIsogeny π) (x : {v : L.lie // L.rsq v = 0}) :
    (expPoint redG ⟨π.tangent x.1, tangent_rsq_zero π x.2⟩).1 =
      π.point (expPoint redL x).1 :=
  expPoint_commutes_of_splitting_commutes redL redG π
    (fun a => splitting_commutes_centralIsogeny redL redG hπ
      (canonicalSplittingAlgClosed_spec redL) (canonicalSplittingAlgClosed_spec redG) a) x

/-- **Compatibility of `E` with Levi subgroups (`baseline/cohomology.tex` L2024)**. -/
theorem expPoint_commutes_levi (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι_inj : Function.Injective ι.tangent)
    (S : Set (L.Point K)) (hS_cent : ∀ s ∈ S, ∀ x : L.Point K, s * x = x * s)
    (hS_lie : ∀ v : G.lie, (∀ s ∈ S, localAd (ι.point s) v = v) → ∃ w : L.lie, ι.tangent w = v)
    (x : {v : L.lie // L.rsq v = 0}) :
    (expPoint redG ⟨ι.tangent x.1, tangent_rsq_zero ι x.2⟩).1 =
      ι.point (expPoint redL x).1 :=
  expPoint_commutes_of_splitting_commutes redL redG ι
    (fun a => splitting_commutes_levi redL redG ι hι_inj S hS_cent hS_lie
      (canonicalSplittingAlgClosed_spec redL) (canonicalSplittingAlgClosed_spec redG) a) x

end Functoriality

/-! ### Part 3: Integration of the open-orbit line `t ↦ E(t • X)` and uniqueness via `lem:rigid` -/

section OpenOrbitLine

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem lie_add_self_int (x : G.lie) : x + x = 0 := by
  have h : x + x = (1 + 1 : K) • x := by rw [add_smul, one_smul]
  rw [h, CharTwo.add_self_eq_zero, zero_smul]

private theorem weightProj_zero_of_not_mem (v : G.lie) {μ : F.P}
    (hμ : μ ∉ d.adSplit.support v) : d.weightProj μ v = 0 := by
  conv_lhs => rw [← d.adSplit.sum_proj v, map_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  exact d.weightProj_other (fun h => hμ (h ▸ hb)) (d.adEig.mp (d.adSplit.weight_proj b v))

/-- **Evaluation on the dense orbit representative (`baseline/cohomology.tex` L2024)**:
`E(X) = y_*`. -/
theorem expPoint_X_eq_yStar (fr : NCompatFrame p) (red : G.Reductive) (rc : d.CascadeParameters)
    (hs : p.RootSpaces) (he : ∀ i, p.member i = rc.root i)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus) :
    let pStar := fr.toRootGroups hs hnod hrank
    let hstr := hs.support.strong p
    let y := yStar hex hp pStar
    let X := (p.curve hstr).tangent
    let hX : G.rsq X = 0 := (p.curve hstr).tangent_rsq
    (expPoint red ⟨X, hX⟩).1 = y := by
  intro pStar hstr y X hX
  have hy : y ^ 2 = 1 := yStar_sq_one fr hs hnod hrank hex hp hw
  have horb := canonicalSplittingAlgClosed_orbit_formula fr red rc hs he hnod hrank hex hp hw
    himp hopp
  have heq : expPoint red ⟨X, hX⟩ = ⟨y, hy⟩ := by
    apply (G.involutionPoints (R := K)).symm.injective
    change involutionEval (expPoint red ⟨X, hX⟩).1 (expPoint red ⟨X, hX⟩).2 =
      involutionEval y hy
    apply AlgHom.ext; intro b
    apply frobenius_inj K 2
    simp only [frobenius_def, ← map_pow]
    have hb2 : b ^ 2 ∈ (G.involutionAction red.smooth).firstInvariants :=
      (G.involutionAction red.smooth).squares_le (Algebra.subset_adjoin ⟨b, rfl⟩)
    obtain ⟨t, ht⟩ := red.tateEvaluation.surjective ⟨b ^ 2, hb2⟩
    obtain ⟨a, rfl⟩ := (canonicalSplittingAlgClosed red).surjective t
    have hbe : b ^ 2 = (red.tateEvaluation (canonicalSplittingAlgClosed red a)).val :=
      (congrArg Subtype.val ht).symm
    rw [hbe, expPoint_pullback_eq_splitting]
    have hev1 := congrArg (fun f : A => (1 : G.Point K).eval f) (horb a)
    simp only [AlgebraAction.pullOrbit_apply, AlgEquiv.coe_toAlgHom, AlgebraAction.orbitAt_eval,
      inv_one, AlgebraAction.act_one] at hev1
    exact hev1.symm
  exact congrArg Subtype.val heq

omit [Algebra.FiniteType K A] in
/-- `localAd (η(w)⁻¹) X = (w²) • X`. -/
private theorem localAd_eta_inv_X (hs : p.RootSpaces) (hex : d.Expansion)
    (hw : d.InvolutiveLongest) (w : Kˣ) :
    localAd (F.T.τ (cocharacter d.η w))⁻¹ (p.curve (hs.support.strong p)).tangent =
      (w : K) ^ 2 • (p.curve (hs.support.strong p)).tangent := by
  let hstr := hs.support.strong p
  rw [← p.tangent_sum hstr, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hwt : F.T.Weight (-β) (p.vectors β) := by
    rw [p.vectors_eq (d.recursion.subset hβ)]
    exact Parameter.vector_weight _
  rw [← map_inv, hwt, character_inv, character_pair, neg_pair]
  have hdeg : Lattice.pair β d.η = 2 := hex.degree_root hw β hβ
  rw [hdeg, zpow_neg, inv_inv, zpow_two, Units.val_mul, ← sq]

/-- **Integration of the line on the open orbit (`baseline/cohomology.tex` L2026–2032)**:
for EVERY `t : K`, `E(t • X) = x̃(t)` (`correctedArc`). -/
theorem expPoint_line_X (fr : NCompatFrame p) (red : G.Reductive) (rc : d.CascadeParameters)
    (hs : p.RootSpaces) (he : ∀ i, p.member i = rc.root i)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus) :
    let pStar := fr.toRootGroups hs hnod hrank
    let hstr := hs.support.strong p
    let hstrStar := hs.support.strong pStar
    let X := (p.curve hstr).tangent
    let hX : G.rsq X = 0 := (p.curve hstr).tangent_rsq
    ∀ t : K,
      (expPoint red ⟨t • X, rsq_smul_zero hX t⟩).1 =
        (correctedArc hex hs.support hp hw pStar hstrStar).specialize t := by
  intro pStar hstr hstrStar X hX t
  by_cases ht : t = 0
  · subst ht
    have h0 : (⟨(0 : K) • X, rsq_smul_zero hX 0⟩ : {v : G.lie // G.rsq v = 0}) =
        ⟨0, G.local_rsq_zero⟩ := Subtype.ext (zero_smul K X)
    rw [h0, expPoint_zero, correctedArc_at, correctedPoint_zero]
  · obtain ⟨w_val, hw_sq⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
    have hw_ne : w_val ≠ 0 := fun h0 => ht (by rw [← hw_sq, h0, zero_pow (by decide)])
    let w : Kˣ := Units.mk0 w_val hw_ne
    have htw : (w : K) ^ 2 = t := hw_sq
    have hsub : (⟨t • X, rsq_smul_zero hX t⟩ : {v : G.lie // G.rsq v = 0}) =
        ⟨localAd (F.T.τ (cocharacter d.η w))⁻¹ X, by rw [localAd_sq, hX, map_zero]⟩ :=
      Subtype.ext (by change t • X = localAd (F.T.τ (cocharacter d.η w))⁻¹ X; rw [localAd_eta_inv_X hs hex hw w, htw])
    rw [hsub, expPoint_equivariant red _ ⟨X, hX⟩,
      expPoint_X_eq_yStar fr red rc hs he hnod hrank hex hp hw himp hopp, inv_inv]
    have hdil := correctedArc_dilates hex hs.support hp hw pStar hstrStar w 1
    rw [mul_one, htw, correctedArc_at, correctedArc_at] at hdil
    rw [correctedArc_at]
    exact hdil

/-- Additivity of the open-orbit one-parameter subgroup `E_X : (K, +) → G(K)` (`thm:exponential`). -/
theorem expPoint_line_X_add (fr : NCompatFrame p) (red : G.Reductive) (rc : d.CascadeParameters)
    (hs : p.RootSpaces) (he : ∀ i, p.member i = rc.root i)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus) :
    let hstr := hs.support.strong p
    let X := (p.curve hstr).tangent
    let hX : G.rsq X = 0 := (p.curve hstr).tangent_rsq
    ∀ s t : K,
      (expPoint red ⟨(s + t) • X, rsq_smul_zero hX (s + t)⟩).1 =
        (expPoint red ⟨s • X, rsq_smul_zero hX s⟩).1 *
          (expPoint red ⟨t • X, rsq_smul_zero hX t⟩).1 := by
  intro hstr X hX s t
  have hline := expPoint_line_X fr red rc hs he hnod hrank hex hp hw himp hopp
  rw [hline (s + t), hline s, hline t, correctedArc_at, correctedArc_at, correctedArc_at]
  exact correctedPoint_add hex hs.support hp hw (fr.toRootGroups hs hnod hrank)
    (hs.support.strong _) s t

/-- Injectivity of `t ↦ E(t • X)` whenever `X ≠ 0` (`baseline/cohomology.tex` L2030). -/
theorem expPoint_line_injective (red : G.Reductive) {x : {v : G.lie // G.rsq v = 0}}
    (hx : x.1 ≠ 0) :
    Function.Injective (fun t : K => (expPoint red ⟨t • x.1, rsq_smul_zero x.2 t⟩).1) := by
  intro s t hst
  have hsub : expPoint red ⟨s • x.1, rsq_smul_zero x.2 s⟩ =
      expPoint red ⟨t • x.1, rsq_smul_zero x.2 t⟩ := Subtype.ext hst
  have hvec : s • x.1 = t • x.1 := congrArg Subtype.val ((expEquiv red).injective hsub)
  exact smul_left_injective K hx hvec

/-- Centrality of the entire line `t ↦ E(t • x)` in `J_x` (`baseline/cohomology.tex` L2031–2032). -/
theorem expPoint_line_central (red : G.Reductive) (x : {v : G.lie // G.rsq v = 0})
    {h : G.Point K} (hh : localAd h x.1 = x.1) (t : K) :
    h * (expPoint red ⟨t • x.1, rsq_smul_zero x.2 t⟩).1 * h⁻¹ =
      (expPoint red ⟨t • x.1, rsq_smul_zero x.2 t⟩).1 :=
  (stabilizer_expPoint_eq red ⟨t • x.1, rsq_smul_zero x.2 t⟩ h).mpr
    (by rw [map_smul, hh])

omit [Algebra.FiniteType K A] in
/-- Every `t ∈ F.T` fixed by `d.w₀` (equivalently in the subtorus `T₀`) fixes `X`. -/
private theorem torus_fixed_fixes_X (hs : p.RootSpaces)
    {t : Fin F.rank → Kˣ}
    (ht : ∀ β ∈ d.cascade, character β t = 1) :
    localAd (F.T.τ t) (p.curve (hs.support.strong p)).tangent =
      (p.curve (hs.support.strong p)).tangent := by
  let hstr := hs.support.strong p
  rw [← p.tangent_sum hstr, map_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hwt : F.T.Weight (-β) (p.vectors β) := by
    rw [p.vectors_eq (d.recursion.subset hβ)]
    exact Parameter.vector_weight _
  rw [hwt, character_neg, ht β hβ, inv_one, Units.val_one, one_smul]

/-- Any `J_X`-fixed vector `v ∈ G.lie` has every nonzero `T`-weight in `d.Γ`. -/
private theorem fixed_by_JX_weights_mem_Gamma (hs : p.RootSpaces) (hex : d.Expansion)
    (hw : d.InvolutiveLongest) {v : G.lie}
    (hfix : ∀ h : G.Point K,
      localAd h (p.curve (hs.support.strong p)).tangent =
        (p.curve (hs.support.strong p)).tangent → localAd h v = v) :
    ∀ μ : F.P, d.weightProj μ v ≠ 0 → μ ∈ d.Γ := by
  intro μ hvμ_ne
  have hμ : μ ∈ d.adSplit.support v := by
    by_contra hnot; exact hvμ_ne (weightProj_zero_of_not_mem v hnot)
  have hpair0 : ∀ c : F.Y, Lattice.pair (μ + d.w₀ μ) c = 0 := by
    intro c
    let y : F.Y := (2 : ℤ) • c - ∑ β ∈ d.cascade, Lattice.pair β c • d.coroot β
    have hβ0 : ∀ β₀ ∈ d.cascade, Lattice.pair β₀ y = 0 := by
      intro β₀ hβ₀
      dsimp only [y]
      rw [pair_sub, pair_smul, pair_sum]
      rw [Finset.sum_eq_single β₀]
      · rw [pair_smul, (d.reflection β₀ (d.recursion.subset hβ₀)).1]; ring
      · intro β hβ hne
        rw [pair_smul, hex.orthogonal hw hβ₀ hβ (Ne.symm hne), mul_zero]
      · intro hnot; exact (hnot hβ₀).elim
    have hco : ∀ s : Kˣ, character μ (cocharacter y s) = 1 := by
      intro s
      have hfix_s : localAd (F.T.τ (cocharacter y s)) v = v :=
        hfix (F.T.τ (cocharacter y s)) (torus_fixed_fixes_X hs fun β hβ => by
          rw [character_pair, hβ0 β hβ, zpow_zero])
      have hproj := congrArg (d.weightProj μ) hfix_s
      have hcomm : d.weightProj μ (localAd (F.T.τ (cocharacter y s)) v) =
          (character μ (cocharacter y s) : K) • d.weightProj μ v := by
        conv_lhs => rw [← d.adSplit.sum_proj v, map_sum, map_sum]
        rw [Finset.sum_eq_single μ]
        · have hwμ := d.adEig.mp (d.adSplit.weight_proj μ v)
          rw [hwμ, map_smul, d.weightProj_same hwμ]; rfl
        · intro b _ hbμ
          have hwb := d.adEig.mp (d.adSplit.weight_proj b v)
          rw [hwb, map_smul, d.weightProj_other hbμ.symm hwb, smul_zero]
        · intro hnot; exact (hnot hμ).elim
      rw [hcomm] at hproj
      exact Units.ext (smul_left_injective K hvμ_ne (by
        change (character μ (cocharacter y s) : K) • d.weightProj μ v = (1 : K) • d.weightProj μ v
        rw [one_smul]; exact hproj))
    have hμy : Lattice.pair μ y = 0 := by
      by_contra hne
      have hpow : ∀ s : Kˣ, s ^ (Lattice.pair μ y).natAbs = 1 := fun s => by
        have hs := hco s
        rw [character_pair] at hs
        rcases Int.natAbs_eq (Lattice.pair μ y) with hpos | hneg
        · rw [hpos, zpow_natCast] at hs; exact hs
        · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at hs; exact hs
      have hpos : 0 < (Lattice.pair μ y).natAbs := Int.natAbs_pos.mpr hne
      have hcard : ∀ s : Kˣ, Polynomial.eval (s : K) (X ^ (Lattice.pair μ y).natAbs - 1 : K[X]) = 0 := by
        intro s
        rw [eval_sub, eval_pow, eval_X, eval_one, ← Units.val_pow_eq_pow_val, hpow s,
          Units.val_one, sub_self]
      have hpoly_zero : (X ^ (Lattice.pair μ y).natAbs - 1 : K[X]) = 0 := by
        apply poly_units_ext; intro s; rw [hcard s, eval_zero]
      have h0 := congrArg (fun q : K[X] => q.coeff 0) hpoly_zero
      rw [coeff_sub, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hpos), coeff_one, ite_eq_left rfl,
        coeff_zero, zero_sub, neg_eq_zero] at h0
      exact one_ne_zero h0
    have hcalc : Lattice.pair μ y = Lattice.pair (μ + d.w₀ μ) c := by
      have hexp := hex μ
      have h1 : Lattice.pair (μ - d.w₀ μ) c =
          ∑ β ∈ d.cascade, Lattice.pair μ (d.coroot β) * Lattice.pair β c := by
        rw [hexp, sum_pair]
        refine Finset.sum_congr rfl fun β _ => by rw [smul_pair]
      have h2 : Lattice.pair μ y =
          2 * Lattice.pair μ c - ∑ β ∈ d.cascade, Lattice.pair β c * Lattice.pair μ (d.coroot β) := by
        dsimp only [y]
        rw [pair_sub, pair_smul, pair_sum]
        congr 1
        refine Finset.sum_congr rfl fun β _ => by rw [pair_smul, mul_comm]
      have hsum_eq : ∑ β ∈ d.cascade, Lattice.pair β c * Lattice.pair μ (d.coroot β) =
          Lattice.pair (μ - d.w₀ μ) c := by
        rw [h1]
        refine Finset.sum_congr rfl fun β _ => mul_comm _ _
      rw [h2, hsum_eq, sub_pair, add_pair]
      ring
    linarith
  rw [d.mem_Γ]
  have hsum0 : μ + d.w₀ μ = 0 := by
    funext i
    have hi := hpair0 (Pi.single i 1)
    unfold Lattice.pair at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa [Pi.single_eq_same] using hi
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  exact eq_neg_of_add_eq_zero_left hsum0

/-- **Lemma `lem:rigid` at `X`** (`baseline/cohomology.tex` L2038–2040):
No nonzero `J_X`-fixed vector `v ∈ G.lie` has pure `η`-weight `-4`. -/
theorem lem_rigid_at_X (fr : NCompatFrame p) (red : G.Reductive) (rc : d.CascadeParameters)
    (hs : p.RootSpaces) (he : ∀ i, p.member i = rc.root i)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus)
    {v : G.lie}
    (hfix : ∀ h : G.Point K,
      localAd h (p.curve (hs.support.strong p)).tangent =
        (p.curve (hs.support.strong p)).tangent → localAd h v = v)
    (hdeg4 : ∀ μ : F.P, d.degree μ ≠ -4 → d.weightProj μ v = 0) :
    v = 0 := by
  let pStar := fr.toRootGroups hs hnod hrank
  let hstr := hs.support.strong p
  let y := yStar hex hp pStar
  have hy : y ^ 2 = 1 := yStar_sq_one fr hs hnod hrank hex hp hw
  let X := (p.curve hstr).tangent
  have hX : G.rsq X = 0 := (p.curve hstr).tangent_rsq
  obtain ⟨z, hgn, _, hz_fix⟩ :=
    exists_z_conjugation_fixing_neg4 fr red hs hnod hrank hex hp hw
  -- Step 1: `localAd z v = v`, hence `localAd z⁻¹ v = v`, since every weight of `v` is in `weightNeg4 d`.
  have hz_v : localAd z v = v := by
    conv_lhs => rw [← d.adSplit.sum_proj v, map_sum]
    conv_rhs => rw [← d.adSplit.sum_proj v]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ_ne0 : d.weightProj μ v = 0
    · change localAd z (d.weightProj μ v) = d.weightProj μ v
      rw [hμ_ne0, map_zero]
    · have hμΓ : μ ∈ d.Γ := fixed_by_JX_weights_mem_Gamma hs hex hw hfix μ hμ_ne0
      have hμ_deg : d.degree μ = -4 := by
        by_contra hne
        exact hμ_ne0 (hdeg4 μ hne)
      have hμ_nz : μ ≠ 0 := fun h0 => by rw [h0, d.degree_zero] at hμ_deg; omega
      have hμ_signed : μ ∈ d.signedRoots := by
        rcases hs.support μ hμ_nz (d.weightProj μ v) hμ_ne0
            (d.adEig.mp (d.adSplit.weight_proj μ v)) with hpos | hneg
        · exact (d.mem_signedRoots μ).mpr (Or.inl hpos)
        · exact (d.mem_signedRoots μ).mpr (Or.inr hneg)
      have hμ_neg : μ ∈ RootWeights.negatedRoots d :=
        (RootWeights.mem_negatedRoots d).mpr
          ⟨hμ_signed, neg_eq_iff_eq_neg.mp ((d.mem_Γ μ).mp hμΓ).symm⟩
      have hμ_w4 : μ ∈ weightNeg4 d := Finset.mem_filter.mpr ⟨hμ_neg, hμ_deg⟩
      obtain ⟨c, hc⟩ := fr.E_spans hs.support hnod hrank hμ_neg (d.adEig.mp (d.adSplit.weight_proj μ v))
      change localAd z (d.adSplit.proj μ v) = d.adSplit.proj μ v
      rw [hc, map_smul, hz_fix μ hμ_w4]
  have hzinv_v : localAd z⁻¹ v = v := by
    have h := congrArg (localAd z⁻¹) hz_v
    rw [← localAd_mul, inv_mul_cancel, localAd_one] at h
    exact h.symm
  -- Step 2: `v' := localAd (z * p.upperProduct 1)⁻¹ v` is `J_n`-fixed and `Ad(u) v' = v`.
  set g := z * p.upperProduct 1
  set v' := localAd g⁻¹ v
  have hv'_fix : ∀ k : G.Point K, k * p.n * k⁻¹ = p.n → localAd k v' = v' := by
    intro k hk
    set k' := g * k * g⁻¹
    have hk'_y : k' * y * k'⁻¹ = y := by
      dsimp only [k', y]
      rw [← hgn]
      calc g * k * g⁻¹ * (g * p.n * g⁻¹) * (g * k * g⁻¹)⁻¹
          = g * (k * p.n * k⁻¹) * g⁻¹ := by group
        _ = g * p.n * g⁻¹ := by rw [hk]
    have hstab := stabilizer_yStar_eq_stabilizer_X fr red rc hs he hnod hrank hex hp hw himp hopp
    have hk'_mem_y : k' ∈ (G.involutionAction red.smooth).stabilizer (involutionEval y hy) := by
      rw [mem_involution_stabilizer_iff red.smooth hy]
      exact hk'_y
    have hk'_mem_X : k' ∈ (G.coneAction red.smooth).stabilizer (coneEval X hX) :=
      hstab ▸ hk'_mem_y
    have hk'_X : localAd k' X = X := (mem_cone_stabilizer_iff red.smooth hX k').mp hk'_mem_X
    have hk'_v : localAd k' v = v := hfix k' hk'_X
    have hcomm : k * g⁻¹ = g⁻¹ * k' := by dsimp only [k']; group
    dsimp only [v']
    rw [← localAd_mul, hcomm, localAd_mul, hk'_v]
  have hu_v' : localAd (p.upperProduct 1) v' = v := by
    dsimp only [v', g]
    rw [← localAd_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, hzinv_v]
  have hn2 : p.n * p.n = 1 := by nth_rw 1 [← hstr.n_inv]; exact inv_mul_cancel _
  have hv'_zero : v' = 0 :=
    lem_rigid_at_n red hs.support hnod hrank hex hw p hn2 himp hv'_fix
      (fun γ hγ => by rw [hu_v']; exact hdeg4 γ hγ)
  rw [← hu_v', hv'_zero, map_zero]

/-- **Uniqueness of the integrated line on the open orbit (`thm:exponential`,
`baseline/cohomology.tex` L2034–2040, UNCONDITIONAL)**:
Any `J_X`-fixed, `η`-dilating involution curve `c' : G.Arc K` with velocity `c'.tangent = X`
agrees pointwise with `cCorr` (and hence with `t ↦ E(t • X)`). -/
theorem expPoint_unique_on_open_orbit (fr : NCompatFrame p) (red : G.Reductive)
    (rc : d.CascadeParameters) (hs : p.RootSpaces) (he : ∀ i, p.member i = rc.root i)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus)
    (c' : G.Arc K)
    (htan : c'.tangent = (p.curve (hs.support.strong p)).tangent)
    (hfix : ∀ h : G.Point K,
      localAd h (p.curve (hs.support.strong p)).tangent =
        (p.curve (hs.support.strong p)).tangent →
      ∀ t : K, h * c'.specialize t * h⁻¹ = c'.specialize t)
    (hdil : c'.Dilates d) :
    let pStar := fr.toRootGroups hs hnod hrank
    let hstrStar := hs.support.strong pStar
    ∀ t : K, c'.specialize t = (correctedArc hex hs.support hp hw pStar hstrStar).specialize t := by
  intro pStar hstrStar
  let hstr := hs.support.strong p
  let vX := (p.curve hstr).tangent
  let hvX : G.rsq vX = 0 := (p.curve hstr).tangent_rsq
  let cCorr := correctedArc hex hs.support hp hw pStar hstrStar
  have hcCorr_tan : cCorr.tangent = vX := by
    rw [correctedArc_tangent hex hs.support hp hw pStar hstrStar]
    have h1 : (pStar.curve hstrStar).tangent = ∑ i : d.cascade, (pStar.member i).minus.vector := by
      rw [← pStar.tangent_sum hstrStar, ← Finset.sum_attach d.cascade pStar.vectors,
        Finset.attach_eq_univ]
      exact Finset.sum_congr rfl fun i _ => pStar.vectors_eq (d.recursion.subset i.property)
    have h2 : (p.curve hstr).tangent = ∑ i : d.cascade, (p.member i).minus.vector := by
      rw [← p.tangent_sum hstr, ← Finset.sum_attach d.cascade p.vectors,
        Finset.attach_eq_univ]
      exact Finset.sum_congr rfl fun i _ => p.vectors_eq (d.recursion.subset i.property)
    dsimp only [vX]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fr.toRootGroups_member hs hnod hrank hex hw i]
  have hcCorr_dil : cCorr.Dilates d := correctedArc_dilates hex hs.support hp hw pStar hstrStar
  have hcCorr_fix : ∀ g : G.Point K, localAd g vX = vX →
      ∀ t : K, g * cCorr.specialize t * g⁻¹ = cCorr.specialize t := fun g hg t => by
    have hline := expPoint_line_X fr red rc hs he hnod hrank hex hp hw himp hopp t
    rw [← hline]
    exact expPoint_line_central red ⟨vX, hvX⟩ hg t
  -- Form the polynomial point `h(t) = c'(t) * cCorr(t)⁻¹ ∈ G(K[X])`.
  let p' : G.Point K[X] := ⟨c'.family⟩
  let pCorr : G.Point K[X] := ⟨cCorr.family⟩
  let h : G.Point K[X] := p' * pCorr⁻¹
  have hp'_at : ∀ t : K, Point.specializeAt t p' = c'.specialize t := fun t => by
    apply Point.ext; apply AlgHom.ext; intro a
    rw [Point.specializeAt_eval, Arc.specialize_eval]
  have hpCorr_at : ∀ t : K, Point.specializeAt t pCorr = cCorr.specialize t := fun t => by
    apply Point.ext; apply AlgHom.ext; intro a
    rw [Point.specializeAt_eval, Arc.specialize_eval]
  have hh_at : ∀ t : K, Point.specializeAt t h = c'.specialize t * (cCorr.specialize t)⁻¹ := fun t => by
    dsimp only [h]
    rw [map_mul, map_inv, hp'_at, hpCorr_at]
  have hh_zero : Point.specializeAt 0 h = 1 := by
    rw [hh_at 0, c'.specialize_zero, cCorr.specialize_zero, inv_one, mul_one]
  suffices hh_one : h = 1 by
    intro t
    have ht := congrArg (Point.specializeAt t) hh_one
    rw [hh_at t, map_one] at ht
    exact mul_inv_eq_one.mp ht
  -- Suppose for contradiction that `h ≠ 1`.
  by_contra hh_ne
  have hex_j : ∃ j : ℕ, 1 ≤ j ∧ ∃ a : A, (h.eval a).coeff j ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hh_ne
    apply Point.ext; apply AlgHom.ext; intro a
    apply AddMonoidAlgebra.ext
    ext n
    rw [Point.one_eval, Polynomial.algebraMap_eq, coeff_C]
    rcases n with _ | n
    · rw [ite_eq_left rfl, coeff_zero_eq_eval_zero, ← Point.specializeAt_eval, hh_zero,
        Point.one_eval, Algebra.algebraMap_self_apply]
    · rw [ite_eq_right (Nat.succ_ne_zero n)]
      exact hnone (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) a
  classical
  set j := Nat.find hex_j
  have hj_spec := Nat.find_spec hex_j
  have hj_ge1 : 1 ≤ j := hj_spec.1
  have hj_lt : ∀ k : ℕ, 1 ≤ k → k < j → ∀ a : A, (h.eval a).coeff k = 0 := fun k hk1 hkj a => by
    by_contra hne
    exact Nat.find_min hex_j hkj ⟨hk1, a, hne⟩
  have hcoeff0 : ∀ a : A, (h.eval a).coeff 0 = G.ε a := fun a => by
    rw [coeff_zero_eq_eval_zero, ← Point.specializeAt_eval, hh_zero, Point.one_eval,
      Algebra.algebraMap_self_apply]
  -- Step A: `j ≥ 2`, since `c'.tangent = vX = cCorr.tangent`.
  have hpCorr_inv : pCorr⁻¹ = pCorr := by
    apply inv_eq_of_mul_eq_one_right
    apply Point.polynomial_ext; intro t
    rw [map_mul, hpCorr_at, map_one]
    nth_rw 1 [← cCorr.specialize_inv t]
    exact inv_mul_cancel _
  have hcoeff1 : ∀ a : A, (h.eval a).coeff 1 = 0 := by
    intro a
    have hpt1 : h.pathTerm 1 = 0 := by
      dsimp only [h]
      rw [hpCorr_inv, Point.pathTerm_mul (by rw [hp'_at, c'.specialize_zero])
        (by rw [hpCorr_at, cCorr.specialize_zero])]
      have h1 : p'.pathTerm 1 = c'.tangent.val := by
        apply Dual.ext; intro b; rw [Point.pathTerm_apply, Arc.tangent_apply]; rfl
      have h2 : pCorr.pathTerm 1 = cCorr.tangent.val := by
        apply Dual.ext; intro b; rw [Point.pathTerm_apply, Arc.tangent_apply]; rfl
      rw [h1, h2, htan, hcCorr_tan]
      exact congrArg Subtype.val (lie_add_self_int vX)
    have h1 := congrArg (fun d : G.Dual => d.lin a) hpt1
    rwa [Point.pathTerm_apply] at h1
  have hj_ge2 : 2 ≤ j := by
    by_contra hlt
    have hj1 : j = 1 := by omega
    obtain ⟨a₀, ha₀⟩ := hj_spec.2
    rw [show Nat.find hex_j = 1 from hj1] at ha₀
    exact ha₀ (hcoeff1 a₀)
  -- Step B: Extract the leading nonzero coefficient `v_j ∈ G.lie` (`v_j ≠ 0`).
  let vlin : A →ₗ[K] K := (Polynomial.lcoeff K j).comp h.eval.toLinearMap
  have hv_prim : (Dual.ofLin G vlin).Primitive := by
    intro a b
    change (h.eval (a * b)).coeff j = G.ε a * (h.eval b).coeff j + G.ε b * (h.eval a).coeff j
    rw [map_mul, Polynomial.coeff_mul]
    have hzero : ∀ x ∈ Finset.antidiagonal j, x ≠ (0, j) → x ≠ (j, 0) →
        (h.eval a).coeff x.1 * (h.eval b).coeff x.2 = 0 := by
      intro ⟨p1, p2⟩ hmem h0j hj0
      have hsum : p1 + p2 = j := Finset.mem_antidiagonal.mp hmem
      have hp1_pos : 1 ≤ p1 := by
        by_contra h0
        have hp10 : p1 = 0 := by omega
        exact h0j (Prod.ext hp10 (by omega))
      have hp1_lt : p1 < j := by
        by_contra hge
        have hp1j : p1 = j := by omega
        exact hj0 (Prod.ext hp1j (by omega))
      rw [hj_lt p1 hp1_pos hp1_lt a, zero_mul]
    have hmem1 : (0, j) ∈ Finset.antidiagonal j := Finset.mem_antidiagonal.mpr (zero_add j)
    have hmem2 : (j, 0) ∈ Finset.antidiagonal j := Finset.mem_antidiagonal.mpr (add_zero j)
    have hne : (0, j) ≠ (j, 0) := fun heq => by
      have := congrArg Prod.fst heq; dsimp at this; omega
    rw [← Finset.add_sum_erase _ _ hmem1,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hmem2⟩),
      Finset.sum_eq_zero (fun x hx => hzero x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)),
      add_zero, hcoeff0 a, hcoeff0 b, mul_comm ((h.eval a).coeff j)]
  let vj : G.lie := ⟨Dual.ofLin G vlin, hv_prim⟩
  have hvj_ne : vj ≠ 0 := by
    obtain ⟨a₀, ha₀⟩ := hj_spec.2
    intro h0
    have := congrArg (fun v : G.lie => v.val.lin a₀) h0
    exact ha₀ this
  -- Step C: `vj` is `J_X`-fixed.
  have hvj_fix : ∀ g : G.Point K, localAd g vX = vX → localAd g vj = vj := by
    intro g hg
    apply Subtype.ext; apply Dual.ext; intro a
    change (h.eval ((conjugate g⁻¹).pull a)).coeff j = (h.eval a).coeff j
    have hpoly : h.eval ((conjugate g⁻¹).pull a) = h.eval a := by
      apply Polynomial.funext; intro t
      rw [← Point.specializeAt_eval, ← Point.specializeAt_eval, hh_at t]
      have hconj := localAd_pull (G := G) g (c'.specialize t * (cCorr.specialize t)⁻¹) a
      rw [hconj]
      have hfix_t : g * (c'.specialize t * (cCorr.specialize t)⁻¹) * g⁻¹ =
          c'.specialize t * (cCorr.specialize t)⁻¹ := by
        calc g * (c'.specialize t * (cCorr.specialize t)⁻¹) * g⁻¹
            = (g * c'.specialize t * g⁻¹) * (g * cCorr.specialize t * g⁻¹)⁻¹ := by group
          _ = c'.specialize t * (cCorr.specialize t)⁻¹ := by
              rw [hfix g hg t, hcCorr_fix g hg t]
      rw [hfix_t]
    rw [hpoly]
  -- Step D: Every nonzero weight `μ` of `vj` lies in `d.Γ` and has `d.degree μ = -(2 * j)`.
  have hvj_eta : ∀ s : Kˣ, localAd (F.T.τ (cocharacter d.η s))⁻¹ vj =
      (s : K) ^ (2 * j) • vj := by
    intro s
    apply Subtype.ext; apply Dual.ext; intro a
    change (h.eval ((conjugate ((F.T.τ (cocharacter d.η s))⁻¹)⁻¹).pull a)).coeff j =
      (s : K) ^ (2 * j) * (h.eval a).coeff j
    have hpoly : h.eval ((conjugate ((F.T.τ (cocharacter d.η s))⁻¹)⁻¹).pull a) =
        (h.eval a).comp (C ((s : K) ^ 2) * X) := by
      apply Polynomial.funext; intro t
      rw [← Point.specializeAt_eval, eval_comp, eval_mul, eval_C, eval_X,
        ← Point.specializeAt_eval, hh_at t, hh_at ((s : K) ^ 2 * t)]
      have hconj := localAd_pull (G := G) (F.T.τ (cocharacter d.η s))⁻¹
        (c'.specialize t * (cCorr.specialize t)⁻¹) a
      rw [hconj, inv_inv]
      have hdil_t : (F.T.τ (cocharacter d.η s))⁻¹ *
            (c'.specialize t * (cCorr.specialize t)⁻¹) * F.T.τ (cocharacter d.η s) =
          c'.specialize ((s : K) ^ 2 * t) * (cCorr.specialize ((s : K) ^ 2 * t))⁻¹ := by
        calc (F.T.τ (cocharacter d.η s))⁻¹ *
              (c'.specialize t * (cCorr.specialize t)⁻¹) * F.T.τ (cocharacter d.η s)
            = ((F.T.τ (cocharacter d.η s))⁻¹ * c'.specialize t * F.T.τ (cocharacter d.η s)) *
              ((F.T.τ (cocharacter d.η s))⁻¹ * cCorr.specialize t * F.T.τ (cocharacter d.η s))⁻¹ := by
                group
          _ = c'.specialize ((s : K) ^ 2 * t) * (cCorr.specialize ((s : K) ^ 2 * t))⁻¹ := by
                rw [hdil s t, hcCorr_dil s t]
      rw [hdil_t]
    rw [hpoly]
    have hcomp_coeff : ∀ (P : K[X]) (c : K) (m : ℕ),
        (P.comp (C c * X)).coeff m = c ^ m * P.coeff m := by
      intro P c m
      conv_lhs => rw [P.as_sum_support]
      rw [Polynomial.sum_comp, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      have hterm : ∀ k : ℕ, ((Polynomial.monomial k (P.coeff k)).comp (C c * X)).coeff m =
          if k = m then c ^ m * P.coeff m else 0 := by
        intro k
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hk : k = m
        · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_comm]
        · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk, mul_zero]
      simp_rw [hterm]
      by_cases hm : m ∈ P.support
      · rw [Finset.sum_eq_single m]
        · rw [ite_eq_left rfl]
        · intro k _ hk; rw [ite_eq_right hk]
        · intro hnot; exact (hnot hm).elim
      · rw [Finset.sum_eq_zero (fun k hk => ite_eq_right (fun heq : k = m => hm (heq ▸ hk))),
          Polynomial.notMem_support_iff.mp hm, mul_zero]
    rw [hcomp_coeff, ← pow_mul]
  have hvj_deg : ∀ μ : F.P, d.weightProj μ vj ≠ 0 → d.degree μ = -(2 * (j : ℤ)) := by
    intro μ hvμ_ne
    have hμ : μ ∈ d.adSplit.support vj := by
      by_contra hnot; exact hvμ_ne (weightProj_zero_of_not_mem vj hnot)
    have hpow : ∀ s : Kˣ, s ^ (-d.degree μ) = s ^ (2 * (j : ℤ)) := fun s => by
      have hproj := congrArg (d.weightProj μ) (hvj_eta s)
      have hcomm : d.weightProj μ (localAd (F.T.τ (cocharacter d.η s))⁻¹ vj) =
          (↑(s ^ (-d.degree μ)) : K) • d.weightProj μ vj := by
        conv_lhs => rw [← d.adSplit.sum_proj vj, map_sum, map_sum]
        rw [Finset.sum_eq_single μ]
        · have hwμ := d.adEig.mp (d.adSplit.weight_proj μ vj)
          rw [← map_inv, hwμ, character_inv, character_pair, zpow_neg, map_smul,
            d.weightProj_same hwμ]; rfl
        · intro b _ hbμ
          have hwb := d.adEig.mp (d.adSplit.weight_proj b vj)
          rw [← map_inv, hwb, map_smul, d.weightProj_other hbμ.symm hwb, smul_zero]
        · intro hnot; exact (hnot hμ).elim
      rw [hcomm, map_smul] at hproj
      have hval := smul_left_injective K hvμ_ne hproj
      apply Units.ext
      rw [hval, show (2 : ℤ) * (j : ℤ) = ((2 * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        Units.val_pow_eq_pow_val]
    have hdiff0 : -d.degree μ - 2 * (j : ℤ) = 0 := by
      by_contra hne
      have h1 : ∀ s : Kˣ, s ^ (-d.degree μ - 2 * (j : ℤ)) = 1 := fun s => by
        rw [zpow_sub, hpow s, mul_inv_cancel]
      have hpos : 0 < (-d.degree μ - 2 * (j : ℤ)).natAbs := Int.natAbs_pos.mpr hne
      have hnat : ∀ s : Kˣ, s ^ (-d.degree μ - 2 * (j : ℤ)).natAbs = 1 := fun s => by
        have hs := h1 s
        rcases Int.natAbs_eq (-d.degree μ - 2 * (j : ℤ)) with hpos' | hneg'
        · rw [hpos', zpow_natCast] at hs; exact hs
        · rw [hneg', zpow_neg, zpow_natCast, inv_eq_one] at hs; exact hs
      have hpoly : (X ^ (-d.degree μ - 2 * (j : ℤ)).natAbs - 1 : K[X]) = 0 := by
        apply poly_units_ext; intro s
        rw [eval_sub, eval_pow, eval_X, eval_one, eval_zero, ← Units.val_pow_eq_pow_val,
          hnat s, Units.val_one, sub_self]
      have hc0 := congrArg (fun q : K[X] => q.coeff 0) hpoly
      rw [coeff_sub, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hpos), coeff_one, ite_eq_left rfl,
        coeff_zero, zero_sub, neg_eq_zero] at hc0
      exact one_ne_zero hc0
    omega
  -- Step E: Contradiction for `j = 2` (by `lem_rigid_at_X`) and `j ≥ 3` (by `weight_zero_of_lt_neg4`).
  by_cases hj2 : j = 2
  · apply hvj_ne
    apply lem_rigid_at_X fr red rc hs he hnod hrank hex hp hw himp hopp hvj_fix
    intro μ hdeg
    by_contra hne
    have := hvj_deg μ hne
    rw [hj2] at this
    omega
  · apply hvj_ne
    rw [← d.adSplit.sum_proj vj]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hne : d.weightProj μ vj = 0
    · exact hne
    · have hμΓ : μ ∈ d.Γ := fixed_by_JX_weights_mem_Gamma hs hex hw hvj_fix μ hne
      have hμdeg : d.degree μ < -4 := by
        have := hvj_deg μ hne; omega
      exact weight_zero_of_lt_neg4 d hex hs.support hμΓ hμdeg (d.adEig.mp (d.adSplit.weight_proj μ vj))

end OpenOrbitLine

/-! ### Part 4: Mod-2 cascade-coroot obstruction (`thm:exponential` `(3)/(1) ⇒ (4)` lattice core) -/

section LatticeObstruction

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A} {F : G.Flag}

/-- **Mod-2 independence of cascade coroots rules out central `μ₂` subgroups generated by any
nonempty sub-sum of cascade coroots (`baseline/cohomology.tex` L2059–2062)**:
if `{d.coroot β | β ∈ d.cascade}` is `𝔽₂`-linearly independent in `F.Y / 2 F.Y`, then no nonempty
subset `S ⊆ d.cascade` has `∑ β ∈ S, d.coroot β ∈ 2 • F.Y`. -/
theorem coroot_indep_cascade_sum_ne_zero_mod2 {d : F.Data}
    (hindep : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val)))
    (S : Finset d.cascade) (hS : S.Nonempty) :
    ¬ ∃ y : F.Y, ∑ β ∈ S, d.coroot β.val = (2 : ℤ) • y := by
  rintro ⟨y, hy⟩
  let g : d.cascade → ZMod 2 := fun β => if β ∈ S then 1 else 0
  have hsum : ∑ β : d.cascade, g β • OrbitLattice.reduce (d.coroot β.val) = 0 := by
    have h1 : ∑ β : d.cascade, g β • OrbitLattice.reduce (d.coroot β.val) =
        ∑ β ∈ S, OrbitLattice.reduce (d.coroot β.val) := by
      have hite : ∀ β : d.cascade, g β • OrbitLattice.reduce (d.coroot β.val) =
          if β ∈ S then OrbitLattice.reduce (d.coroot β.val) else 0 := fun β => by
        dsimp only [g]
        split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext β; simp
    have hred_sum : ∑ β ∈ S, OrbitLattice.reduce (d.coroot β.val) =
        OrbitLattice.reduce (∑ β ∈ S, d.coroot β.val) := by
      funext i
      simp only [OrbitLattice.reduce, Finset.sum_apply, Int.cast_sum]
    rw [h1, hred_sum, hy]
    funext i
    simp only [OrbitLattice.reduce, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat,
      Pi.zero_apply]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  obtain ⟨β₀, hβ₀⟩ := hS
  have h0 := Fintype.linearIndependent_iff.mp hindep g hsum β₀
  dsimp only [g] at h0
  rw [ite_eq_left hβ₀] at h0
  exact one_ne_zero h0

/-- **Specialization to `d.η = ∑_{β ∈ d.cascade} β^∨` (`baseline/cohomology.tex` L2060–2062)**:
when `d.cascade` is nonempty and its coroots are `𝔽₂`-independent, `d.η ∉ 2 • F.Y`. -/
theorem coroot_indep_eta_not_even {d : F.Data}
    (hindep : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val)))
    (hne : d.cascade.Nonempty) :
    ¬ ∃ y : F.Y, d.η = (2 : ℤ) • y := by
  have hne' : (Finset.univ : Finset d.cascade).Nonempty := by
    obtain ⟨β, hβ⟩ := hne
    exact ⟨⟨β, hβ⟩, Finset.mem_univ _⟩
  have hsum : ∑ β : d.cascade, d.coroot β.val = d.η := by
    change ∑ β : d.cascade, d.coroot β.val = ∑ β ∈ d.cascade, d.coroot β
    rw [← Finset.sum_attach d.cascade d.coroot, Finset.attach_eq_univ]
  simpa only [hsum] using coroot_indep_cascade_sum_ne_zero_mod2 hindep Finset.univ hne'

/-- **Mod-2 independence of cascade coroots excludes every long root from `weightNeg4 d`**
(in types `A` and `C`, every root in `weightNeg4 d` would be long, so no `t²` correction occurs). -/
theorem coroot_indep_no_long_weightNeg4 [Infinite K] {d : F.Data} (hs : d.Signed) (he : d.Expansion)
    (hw : d.InvolutiveLongest)
    (hindep : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val)))
    {α : F.P} (hα : α ∈ weightNeg4 d)
    (hlong : ∀ β ∈ d.cascade, Lattice.pair α (d.coroot β) ≠ 0 → d.metric β β ≤ d.metric α α) :
    False := by
  have hmem := Finset.mem_filter.mp hα
  have hα_s : α ∈ d.signedRoots := ((RootWeights.mem_negatedRoots d).mp hmem.1).1
  have hα_w : d.w₀ α = -α := ((RootWeights.mem_negatedRoots d).mp hmem.1).2
  have hα_deg : d.degree α = -4 := hmem.2
  rcases coroot_indep_forces_long_in_cascade hs he hindep hα_s hα_w hlong with hc | hnc
  · have := he.degree_root hw α hc; omega
  · have h1 := he.degree_root hw (-α) hnc
    have h2 : d.degree (-α) = -d.degree α := by
      unfold Data.degree; exact neg_pair α d.η
    omega

end LatticeObstruction

/-! ### Part 5: Explicit matrix exponential `x ↦ 1 + x` for `SL_m` and `Sp_{2n}` over ANY char-2 field -/

section MatrixExponential

open Matrix

variable {K : Type*} [Field K] [CharP K 2] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In characteristic two, `X² = 0` implies `(1 + X)² = 1`. -/
theorem matrix_one_add_sq_one {X : Matrix ι ι K} (hX : X ^ 2 = 0) :
    (1 + X) ^ 2 = 1 := by
  rw [pow_two] at hX ⊢
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hX, add_zero, add_assoc]
  have hxx : X + X = 0 := by
    ext i j; exact CharTwo.add_self_eq_zero (X i j)
  rw [hxx, add_zero]

/-- In characteristic two, `X² = 0` implies `det (1 + X) = 1` over EVERY char-2 field `K`. -/
theorem matrix_one_add_det_one {X : Matrix ι ι K} (hX : X ^ 2 = 0) :
    (1 + X).det = 1 := by
  apply frobenius_inj K 2
  simp only [frobenius_def, ← Matrix.det_pow, matrix_one_add_sq_one hX, Matrix.det_one, one_pow]

/-- In characteristic two, `trace (X²) = (trace X)²` for every square matrix `X`. -/
theorem matrix_trace_sq_eq_trace_pow_two (X : Matrix ι ι K) :
    (X ^ 2).trace = X.trace ^ 2 := by
  rw [pow_two]
  simp only [Matrix.trace, Matrix.diag_apply]
  have hsum_sq : ∀ (s : Finset ι) (f : ι → K), (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, add_sq_char2_int, ih, Finset.sum_insert ha]
  rw [hsum_sq]
  simp only [Matrix.mul_apply]
  have hsplit : ∀ i : ι, ∑ j : ι, X i j * X j i =
      (X i i) ^ 2 + ∑ j ∈ Finset.univ.erase i, X i j * X j i := fun i => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  suffices hoff : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, X i j * X j i = 0 by
    rw [hoff, add_zero]
  let S : Finset (ι × ι) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hS : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, X i j * X j i =
      ∑ p ∈ S, X p.1 p.2 * X p.2 p.1 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp [ne_comm]
  rw [hS]
  let e := Fintype.equivFin ι
  let S_lt := S.filter fun p => e p.1 < e p.2
  let S_gt := S.filter fun p => e p.2 < e p.1
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun p _ h1 h2 => lt_asymm h1 h2
  have hunion : S_lt ∪ S_gt = S := by
    ext p
    simp only [S_lt, S_gt, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hne
      have he : e p.1 ≠ e p.2 := fun h => hne (e.injective h)
      rcases lt_or_gt_of_ne he with hlt | hgt
      · exact Or.inl ⟨hne, hlt⟩
      · exact Or.inr ⟨hne, hgt⟩
  rw [← hunion, Finset.sum_union hdisj]
  have hgt_eq : ∑ p ∈ S_gt, X p.1 p.2 * X p.2 p.1 = ∑ p ∈ S_lt, X p.1 p.2 * X p.2 p.1 := by
    refine Finset.sum_bij (fun p _ => Prod.swap p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_lt, S_gt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨Ne.symm hp.1, hp.2⟩
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro p hp
      refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
      simp only [S_lt, S_gt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨Ne.symm hp.1, hp.2⟩
    · intro p _; exact mul_comm _ _
  rw [hgt_eq]
  exact CharTwo.add_self_eq_zero _

/-- In characteristic two, every square-zero matrix automatically has trace zero (`X ∈ sl_m`). -/
theorem matrix_trace_zero_of_sq_zero {X : Matrix ι ι K} (hX : X ^ 2 = 0) :
    X.trace = 0 := by
  apply frobenius_inj K 2
  simp only [frobenius_def, zero_pow (by decide : 2 ≠ 0), ← matrix_trace_sq_eq_trace_pow_two,
    hX, Matrix.trace_zero]

omit [CharP K 2] in
/-- Additivity of `t ↦ 1 + t • X` when `X² = 0` (`𝔾_a → SL_m`). -/
theorem matrix_one_add_add {X : Matrix ι ι K} (hX : X ^ 2 = 0) (s t : K) :
    1 + (s + t) • X = (1 + s • X) * (1 + t • X) := by
  rw [pow_two] at hX
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, hX, smul_zero,
    add_zero, add_smul]
  abel

omit [CharP K 2] in
/-- `GL_m`-equivariance of `X ↦ 1 + X`. -/
theorem matrix_one_add_conj (g : GL ι K) (X : Matrix ι ι K) :
    g.val * (1 + X) * (g⁻¹).val = 1 + g.val * X * (g⁻¹).val := by
  rw [mul_add, mul_one, add_mul, Units.mul_inv]

/-- **Symplectic adjoint identity (`baseline/cohomology.tex` L2072–2073)**:
if `X² = 0` and `Xᵀ J + J X = 0` (`X ∈ sp(J)`), then `(1 + X)ᵀ J (1 + X) = J` (`1 + X ∈ Sp(J)`). -/
theorem matrix_one_add_symplectic {J X : Matrix ι ι K} (hX : X ^ 2 = 0)
    (hsp : Xᵀ * J + J * X = 0) :
    (1 + X)ᵀ * J * (1 + X) = J := by
  have hXTJ : Xᵀ * J = J * X := by
    have h := congrArg (· + J * X) hsp
    have h0 : J * X + J * X = 0 := by ext i j; exact CharTwo.add_self_eq_zero _
    rwa [zero_add, add_assoc, h0, add_zero] at h
  rw [pow_two] at hX
  calc (1 + X)ᵀ * J * (1 + X)
      = (1 + Xᵀ) * J * (1 + X) := by rw [Matrix.transpose_add, Matrix.transpose_one]
    _ = (J + Xᵀ * J) * (1 + X) := by rw [add_mul, one_mul]
    _ = (J + Xᵀ * J) + (J * X + Xᵀ * J * X) := by rw [mul_add, mul_one, add_mul]
    _ = J + (Xᵀ * J + J * X) + (Xᵀ * J) * X := by abel
    _ = J + 0 + (J * X) * X := by rw [hsp, hXTJ]
    _ = J + J * (X * X) := by rw [add_zero, Matrix.mul_assoc]
    _ = J := by rw [hX, Matrix.mul_zero, add_zero]

omit [CharP K 2] in
/-- **Condition (3) holds unconditionally for `x ↦ 1 + x` on `SL_m` and `Sp_{2n}`**:
`1 + t • X` commutes with `Y` iff `t = 0` or `[X, Y] = 0`. -/
theorem matrix_one_add_commute_iff (X Y : Matrix ι ι K) (t : K) :
    (1 + t • X) * Y = Y * (1 + t • X) ↔ t = 0 ∨ X * Y = Y * X := by
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm]
  constructor
  · intro h
    have h' := add_left_cancel h
    by_cases ht : t = 0
    · exact Or.inl ht
    · right
      have hinv := congrArg (t⁻¹ • ·) h'
      rwa [smul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul, one_smul] at hinv
  · rintro (rfl | hXY)
    · simp
    · rw [hXY]

/-- Explicit equivariant bijection `x ↦ 1 + x` between square-zero matrices and involutions in
`SL_m(K)` over every characteristic-two field `K`. -/
def matrix_one_add_bijection_SL :
    {X : Matrix ι ι K // X ^ 2 = 0} ≃ {M : Matrix.SpecialLinearGroup ι K // M ^ 2 = 1} where
  toFun X :=
    ⟨⟨1 + X.1, matrix_one_add_det_one X.2⟩, by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      exact congrArg (fun M : Matrix ι ι K => M i j) (matrix_one_add_sq_one X.2)⟩
  invFun M :=
    ⟨M.1.val + 1, by
      have hM2 : M.1.val ^ 2 = 1 := by
        ext i j; exact congrArg (fun N : Matrix.SpecialLinearGroup ι K => N.val i j) M.2
      rw [pow_two, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, ← pow_two, hM2]
      have h1 : (1 : Matrix ι ι K) + 1 = 0 := by ext i j; exact CharTwo.add_self_eq_zero _
      have hM : M.1.val + M.1.val = 0 := by ext i j; exact CharTwo.add_self_eq_zero _
      calc 1 + M.1.val + (M.1.val + 1) = (1 + 1) + (M.1.val + M.1.val) := by abel
        _ = 0 := by rw [h1, hM, add_zero]⟩
  left_inv X := by
    apply Subtype.ext
    change (1 + X.1) + 1 = X.1
    have h1 : (1 : Matrix ι ι K) + 1 = 0 := by ext i j; exact CharTwo.add_self_eq_zero _
    rw [add_comm 1 X.1, add_assoc, h1, add_zero]
  right_inv M := by
    apply Subtype.ext; apply Matrix.SpecialLinearGroup.ext; intro i j
    change (1 + (M.1.val + 1)) i j = M.1.val i j
    have h1 : (1 : Matrix ι ι K) + 1 = 0 := by ext a b; exact CharTwo.add_self_eq_zero _
    rw [add_comm M.1.val 1, ← add_assoc, h1, zero_add]

/-- Explicit equivariant bijection `x ↦ 1 + x` between square-zero symplectic matrices and
symplectic involutions over every characteristic-two field `K` (for any form `J`). -/
def matrix_one_add_bijection_Sp (J : Matrix ι ι K) :
    {X : Matrix ι ι K // X ^ 2 = 0 ∧ Xᵀ * J + J * X = 0} ≃
      {M : Matrix ι ι K // M ^ 2 = 1 ∧ Mᵀ * J * M = J} where
  toFun X := ⟨1 + X.1, matrix_one_add_sq_one X.2.1, matrix_one_add_symplectic X.2.1 X.2.2⟩
  invFun M :=
    ⟨M.1 + 1, by
      have h1 : (1 : Matrix ι ι K) + 1 = 0 := by ext i j; exact CharTwo.add_self_eq_zero _
      have hM : M.1 + M.1 = 0 := by ext i j; exact CharTwo.add_self_eq_zero _
      refine ⟨?_, ?_⟩
      · rw [pow_two, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, ← pow_two, M.2.1]
        calc 1 + M.1 + (M.1 + 1) = (1 + 1) + (M.1 + M.1) := by abel
          _ = 0 := by rw [h1, hM, add_zero]
      · have hMTJ : M.1ᵀ * J = J * M.1 := by
          have hmul := congrArg (· * M.1) M.2.2
          rwa [Matrix.mul_assoc (M.1ᵀ * J), ← pow_two, M.2.1, Matrix.mul_one] at hmul
        rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, one_mul, mul_add, mul_one, hMTJ]
        have hJ : J + J = 0 := by ext i j; exact CharTwo.add_self_eq_zero _
        have hJM : J * M.1 + J * M.1 = 0 := by ext i j; exact CharTwo.add_self_eq_zero _
        calc J * M.1 + J + (J * M.1 + J) = (J * M.1 + J * M.1) + (J + J) := by abel
          _ = 0 := by rw [hJM, hJ, add_zero]⟩
  left_inv X := by
    apply Subtype.ext
    change (1 + X.1) + 1 = X.1
    have h1 : (1 : Matrix ι ι K) + 1 = 0 := by ext i j; exact CharTwo.add_self_eq_zero _
    rw [add_comm 1 X.1, add_assoc, h1, add_zero]
  right_inv M := by
    apply Subtype.ext
    change 1 + (M.1 + 1) = M.1
    have h1 : (1 : Matrix ι ι K) + 1 = 0 := by ext i j; exact CharTwo.add_self_eq_zero _
    rw [add_comm M.1 1, ← add_assoc, h1, zero_add]

end MatrixExponential

/-! ### Part 6: Concrete Rank-1 Contrast `SL₂` vs `PGL₂` over EVERY characteristic-two field `K` -/

section RankOneContrast

attribute [local instance] PGL2.finite_type

variable (K : Type) [Field K] [CharP K 2]

/-- **Condition (2) holds unconditionally for `SL₂` over EVERY characteristic-two field `K`**:
the map `x ↦ 1 + x` induces an explicit `K`-algebra isomorphism
`(SL2.group K).Involutions ≃ₐ[K] (SL2.group K).Cone` (`I_{SL₂} ≃ N_{SL₂}`). -/
def sl2_involutions_equiv_cone :
    (SL2.group K).Involutions ≃ₐ[K] (SL2.group K).Cone := by
  let q := (SL2.group K).polyD.restrict
  let r := Inversion.restrict (SL2.group K).σ
  have : Nontrivial (SL2.group K).Cone :=
    (SL2.coneAt K ![(0 : K), 0, 0] (by simp)).toRingHom.domain_nontrivial
  have : CharP (SL2.group K).Cone 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (SL2.group K).Cone) 2 (by decide)
  have : Nontrivial (SL2.group K).Involutions :=
    (involutionEval (G := SL2.group K) 1 (one_pow 2)).toRingHom.domain_nontrivial
  have : CharP (SL2.group K).Involutions 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (SL2.group K).Involutions) 2 (by decide)
  have : IsReduced (SL2.group K).Cone := (SL2.group K).polyD.cone_reduced
  have : IsReduced (SL2.group K).Involutions := Inversion.locus_reduced (SL2.group K).σ
  -- Forward map `k[I_{SL₂}] →ₐ[K] k[N_{SL₂}]` sending `a, e ↦ 1 + h`, `b ↦ u`, `c ↦ v`.
  have hdet : (1 + q (SL2.h K)) * (1 + q (SL2.h K)) - q (SL2.u K) * q (SL2.v K) = 1 := by
    rw [← pow_two, add_sq_char2_int, one_pow, SL2.square_on_cone K, sub_eq_add_neg,
      CharTwo.neg_eq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  let M : SL2.Mat (SL2.group K).Cone :=
    SL2.matrix (1 + q (SL2.h K)) (q (SL2.u K)) (q (SL2.v K)) (1 + q (SL2.h K)) hdet
  let evM : SL2.Coord K →ₐ[K] (SL2.group K).Cone := SL2.evaluate K M
  have hev_σ : evM.comp (SL2.group K).σ = evM := by
    apply SL2.hom_ext K
    intro i j
    fin_cases i <;> fin_cases j
    · change evM ((SL2.group K).σ (SL2.a K)) = evM (SL2.a K)
      rw [SL2.σ_a, SL2.eval_entry, SL2.eval_entry]; rfl
    · change evM ((SL2.group K).σ (SL2.b K)) = evM (SL2.b K)
      rw [SL2.σ_b]
    · change evM ((SL2.group K).σ (SL2.c K)) = evM (SL2.c K)
      rw [SL2.σ_c]
    · change evM ((SL2.group K).σ (SL2.e K)) = evM (SL2.e K)
      rw [SL2.σ_e, SL2.eval_entry, SL2.eval_entry]; rfl
  have hker : (Inversion.equations (SL2.group K).σ).radical ≤ RingHom.ker evM.toRingHom := by
    apply radical_le_ker _ _ inferInstance
    rw [Inversion.equations, Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    change evM (a - (SL2.group K).σ a) = 0
    rw [map_sub, ← AlgHom.comp_apply, hev_σ, sub_self]
  let fwd : (SL2.group K).Involutions →ₐ[K] (SL2.group K).Cone :=
    Ideal.Quotient.liftₐ _ evM (fun _ ha => hker ha)
  -- Backward map `k[N_{SL₂}] →ₐ[K] k[I_{SL₂}]` sending `h ↦ a + 1`, `u ↦ b`, `v ↦ c`.
  let yv : Fin 3 → (SL2.group K).Involutions := ![r (SL2.a K + 1), r (SL2.b K), r (SL2.c K)]
  have hrel : yv 0 ^ 2 + yv 1 * yv 2 = 0 := by
    change (r (SL2.a K + 1)) ^ 2 + r (SL2.b K) * r (SL2.c K) = 0
    have htr := congrArg r (SL2.trace_relation K)
    rw [map_mul, map_add (f := r) ((SL2.a K + 1) ^ 2), map_pow, map_mul] at htr
    have hta : r (SL2.t K) = 0 := by
      change r (SL2.a K + SL2.e K) = 0
      rw [map_add, ← SL2.σ_a K, Inversion.restrict_apply]
      exact CharTwo.add_self_eq_zero _
    rw [hta, mul_zero] at htr
    exact htr.symm
  let bwd : (SL2.group K).Cone →ₐ[K] (SL2.group K).Involutions := SL2.coneAt K yv hrel
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · -- `fwd.comp bwd = id` on `k[N_{SL₂}]`
    apply Ideal.Quotient.algHom_ext K
    apply SL2.jet_ext K
    · change fwd (bwd (q (SL2.h K))) = q (SL2.h K)
      dsimp only [bwd, q]
      rw [SL2.coneAt_restrict, SL2.atMatrix_h]
      change evM (SL2.a K + 1) = q (SL2.h K)
      rw [map_add, map_one, SL2.eval_entry]
      change (1 + q (SL2.h K)) + 1 = q (SL2.h K)
      rw [add_comm 1 (q (SL2.h K)), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · change fwd (bwd (q (SL2.u K))) = q (SL2.u K)
      dsimp only [bwd, q]
      rw [SL2.coneAt_restrict, SL2.atMatrix_u]
      exact SL2.eval_entry K M 0 1
    · change fwd (bwd (q (SL2.v K))) = q (SL2.v K)
      dsimp only [bwd, q]
      rw [SL2.coneAt_restrict, SL2.atMatrix_v]
      exact SL2.eval_entry K M 1 0
  · -- `bwd.comp fwd = id` on `k[I_{SL₂}]`
    apply Ideal.Quotient.algHom_ext K
    apply SL2.hom_ext K
    intro i j
    fin_cases i <;> fin_cases j
    · change bwd (evM (SL2.a K)) = r (SL2.a K)
      rw [SL2.eval_entry]
      change bwd (1 + q (SL2.h K)) = r (SL2.a K)
      rw [map_add, map_one]
      dsimp only [bwd, q]
      rw [SL2.coneAt_restrict, SL2.atMatrix_h]
      change 1 + r (SL2.a K + 1) = r (SL2.a K)
      rw [map_add, map_one, add_comm (r (SL2.a K)) 1, ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
    · change bwd (evM (SL2.b K)) = r (SL2.b K)
      rw [SL2.eval_entry]
      change bwd (q (SL2.u K)) = r (SL2.b K)
      dsimp only [bwd, q]
      rw [SL2.coneAt_restrict, SL2.atMatrix_u]; rfl
    · change bwd (evM (SL2.c K)) = r (SL2.c K)
      rw [SL2.eval_entry]
      change bwd (q (SL2.v K)) = r (SL2.c K)
      dsimp only [bwd, q]
      rw [SL2.coneAt_restrict, SL2.atMatrix_v]; rfl
    · change bwd (evM (SL2.e K)) = r (SL2.e K)
      rw [SL2.eval_entry]
      change bwd (1 + q (SL2.h K)) = r (SL2.e K)
      rw [map_add, map_one]
      dsimp only [bwd, q]
      rw [SL2.coneAt_restrict, SL2.atMatrix_h]
      change 1 + r (SL2.a K + 1) = r (SL2.e K)
      rw [map_add, map_one, add_comm (r (SL2.a K)) 1, ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add, ← SL2.σ_a K, Inversion.restrict_apply]

/-- **Condition (2) fails unconditionally for `PGL₂` over EVERY characteristic-two field `K`**:
`I_{PGL₂}` and `N_{PGL₂}` are not isomorphic as `K`-schemes (or even as abstract rings). -/
theorem pgl2_involutions_not_iso_cone :
    ¬ Nonempty ((PGL2.group K).Involutions ≃ₐ[K] (PGL2.group K).Cone) :=
  PGL2.Cotner.involutions_not_iso_cone K

/-- **Condition (3) fails unconditionally for `PGL₂` over EVERY characteristic-two field `K`**:
For `X = E_{21}` (`X² = 0`) and `H = E_{12}` in `pgl₂ = gl₂ / K·I`, `[X, H] = I ∈ K·I` so
`H ∈ ker(ad X)` in `pgl₂`, yet for every `t ≠ 0`,
`Ad(1 + t • X)(H) - H = t • I + t² • X ∉ K·I`. -/
theorem pgl2_condition3_fails :
    let X : Matrix (Fin 2) (Fin 2) K := !![0, 0; 1, 0]
    let H : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]
    X ^ 2 = 0 ∧
    (∃ c : K, X * H + H * X = c • (1 : Matrix (Fin 2) (Fin 2) K)) ∧
    ∀ t : K, t ≠ 0 →
      ¬ ∃ c : K, (1 + t • X) * H * (1 + t • X) + H = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  intro X H
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, pow_two, Matrix.mul_apply]
  · refine ⟨1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, H]
  · intro t ht ⟨c, hc⟩
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) hc
    simp only [X, H, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, Fin.isValue] at h10
    have hneq : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    rw [ite_eq_right hneq, mul_zero, zero_add] at h10
    exact mul_ne_zero ht ht h10

end RankOneContrast

/-! ### Part 7: Packaged 4-way equivalence (`thm_exponential_four_way`) -/

section FourWayEquivalence

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A}

/-- Dual-number point `1 + ε v ∈ G(K[ε]/(ε²))` associated to `v : G.lie`. -/
private def liePointInt (G : AffineGroup K A) (v : G.lie) : G.Point (Trunc K 2) :=
  DualTest.point (G := G) (S := K) (v := v.val.lin) (by
    intro a b
    have h := (G.mem_lie v.val).mp v.property a b
    simpa [Point.one_eval, Algebra.smul_def, mul_comm] using h)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem liePointInt_origin (v : G.lie) (a : A) :
    DualTest.origin K K ((liePointInt G v).eval a) = G.ε a := by
  have h := congrArg (fun p : G.Point K => p.eval a) (DualTest.point_origin (G := G) (S := K)
    (v := v.val.lin) (by
      intro x y
      have hz := (G.mem_lie v.val).mp v.property x y
      simpa [Point.one_eval, Algebra.smul_def, mul_comm] using hz))
  simpa [liePointInt, Point.extend_eval, Point.one_eval] using h

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem liePointInt_slope (v : G.lie) (a : A) :
    DualTest.slope K K ((liePointInt G v).eval a) = v.val.lin a := by
  have h := LinearMap.congr_fun (DualTest.point_slope (G := G) (S := K)
    (v := v.val.lin) (by
      intro x y
      have hz := (G.mem_lie v.val).mp v.property x y
      simpa [Point.one_eval, Algebra.smul_def, mul_comm] using hz)) a
  simpa [liePointInt] using h

omit [CharP K 2] [IsAlgClosed K] in
private theorem trunc_two_ext_int {u v : Trunc K 2}
    (h0 : DualTest.origin K K u = DualTest.origin K K v)
    (h1 : DualTest.slope K K u = DualTest.slope K K v) : u = v := by
  obtain ⟨p, rfl⟩ := cut_surjective (K := K) 2 u
  obtain ⟨q, rfl⟩ := cut_surjective (K := K) 2 v
  rw [DualTest.origin_cut, DualTest.origin_cut] at h0
  rw [DualTest.slope_cut, DualTest.slope_cut] at h1
  apply cut_eq_iff.mpr
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub]
  rcases Nat.lt_succ_iff.mp hd with rfl | h0'
  · exact sub_eq_zero.mpr h1
  · rcases Nat.eq_zero_of_le_zero h0' with rfl
    exact sub_eq_zero.mpr h0

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem conv_origin_slope (f g : A →ₗ[K] Trunc K 2) (a : A) :
    DualTest.origin K K (G.conv f g a) =
      G.conv ((DualTest.origin K K).toLinearMap.comp f)
        ((DualTest.origin K K).toLinearMap.comp g) a ∧
    DualTest.slope K K (G.conv f g a) =
      G.conv ((DualTest.origin K K).toLinearMap.comp f) ((DualTest.slope K K).comp g) a +
      G.conv ((DualTest.slope K K).comp f) ((DualTest.origin K K).toLinearMap.comp g) a := by
  rw [AffineGroup.conv_apply, AffineGroup.conv_apply, AffineGroup.conv_apply, AffineGroup.conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ =>
    refine ⟨?_, ?_⟩
    · rw [map_add, map_add, map_add, h₁.1, h₂.1]
    · rw [map_add, map_add, map_add, map_add, h₁.2, h₂.2]; abel
  | tmul b c =>
    refine ⟨?_, ?_⟩
    · rw [pair_tmul, pair_tmul, map_mul]; rfl
    · rw [pair_tmul, pair_tmul, pair_tmul, DualTest.slope_mul]
      change DualTest.origin K K (f b) * DualTest.slope K K (g c) +
          DualTest.origin K K (g c) * DualTest.slope K K (f b) =
        DualTest.origin K K (f b) * DualTest.slope K K (g c) +
          DualTest.slope K K (f b) * DualTest.origin K K (g c)
      ring

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem liePointInt_inv (v : G.lie) : (liePointInt G v)⁻¹ = liePointInt G v := by
  apply inv_eq_of_mul_eq_one_right
  apply Point.ext; apply AlgHom.ext; intro a
  have hmul : (liePointInt G v * liePointInt G v).eval a =
      G.conv (liePointInt G v).eval.toLinearMap (liePointInt G v).eval.toLinearMap a := by
    rw [Point.mul_eval, AffineGroup.conv_apply]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b c => simp only [Algebra.TensorProduct.productMap_apply_tmul, pair_tmul]; rfl
  apply trunc_two_ext_int
  · rw [hmul, Point.one_eval, AlgHom.commutes, (conv_origin_slope _ _ a).1]
    have horg : (DualTest.origin K K).toLinearMap.comp (liePointInt G v).eval.toLinearMap =
        (1 : G.Point K).eval.toLinearMap := by
      ext b; exact liePointInt_origin v b
    rw [horg, AffineGroup.one_conv]
    rfl
  · rw [hmul, Point.one_eval]
    have hs1 : DualTest.slope K K (algebraMap K (Trunc K 2) (G.ε a)) = 0 :=
      DualTest.slope_constant (G.ε a)
    rw [hs1, (conv_origin_slope _ _ a).2]
    have horg : (DualTest.origin K K).toLinearMap.comp (liePointInt G v).eval.toLinearMap =
        (1 : G.Point K).eval.toLinearMap := by
      ext b; exact liePointInt_origin v b
    have hslp : (DualTest.slope K K).comp (liePointInt G v).eval.toLinearMap = v.val.lin := by
      ext b; exact liePointInt_slope v b
    rw [horg, hslp, AffineGroup.one_conv, AffineGroup.conv_one]
    exact CharTwo.add_self_eq_zero _

omit [IsAlgClosed K] in
/-- Dual-number characterization of `ker(ad x)`:
`liePointInt G v` stabilizes `x` over `K[ε]/(ε²)` iff `G.model.ad x v = 0`. -/
private theorem liePointInt_cone_stab_iff (x v : G.lie) :
    G.adj (liePointInt G v)⁻¹ (G.scalarLie (Trunc K 2) x) = G.scalarLie (Trunc K 2) x ↔
      G.model.ad x v = 0 := by
  have horg_v : (DualTest.origin K K).toLinearMap.comp (liePointInt G v).eval.toLinearMap =
      (1 : G.Point K).eval.toLinearMap := by
    ext b; exact liePointInt_origin v b
  have hslp_v : (DualTest.slope K K).comp (liePointInt G v).eval.toLinearMap = v.val.lin := by
    ext b; exact liePointInt_slope v b
  have horg_x : (DualTest.origin K K).toLinearMap.comp (G.scalarLie (Trunc K 2) x) = x.val.lin := by
    ext b
    change DualTest.origin K K (algebraMap K (Trunc K 2) (x.val.lin b)) = x.val.lin b
    exact AlgHom.commutes (DualTest.origin K K) (x.val.lin b)
  have hslp_x : (DualTest.slope K K).comp (G.scalarLie (Trunc K 2) x) = 0 := by
    ext b
    exact DualTest.slope_constant (x.val.lin b)
  have hadj_calc : ∀ a : A,
      DualTest.origin K K (G.adj (liePointInt G v)⁻¹ (G.scalarLie (Trunc K 2) x) a) = x.val.lin a ∧
      DualTest.slope K K (G.adj (liePointInt G v)⁻¹ (G.scalarLie (Trunc K 2) x) a) =
        (G.model.ad x v).val.lin a := by
    intro a
    rw [AffineGroup.adj, inv_inv, liePointInt_inv]
    have h1 := conv_origin_slope (G := G)
      (G.conv (liePointInt G v).eval.toLinearMap (G.scalarLie (Trunc K 2) x))
      (liePointInt G v).eval.toLinearMap a
    have hmid_org : (DualTest.origin K K).toLinearMap.comp
        (G.conv (liePointInt G v).eval.toLinearMap (G.scalarLie (Trunc K 2) x)) = x.val.lin := by
      ext b
      change DualTest.origin K K (G.conv _ _ b) = x.val.lin b
      rw [(conv_origin_slope _ _ b).1, horg_v, horg_x, AffineGroup.one_conv]
    have hmid_slp : (DualTest.slope K K).comp
        (G.conv (liePointInt G v).eval.toLinearMap (G.scalarLie (Trunc K 2) x)) =
        G.conv v.val.lin x.val.lin := by
      ext b
      change DualTest.slope K K (G.conv _ _ b) = G.conv v.val.lin x.val.lin b
      rw [(conv_origin_slope _ _ b).2, hslp_x, AffineGroup.conv_zero_right, LinearMap.zero_apply,
        zero_add, hslp_v, horg_x]
    rw [hmid_org, hmid_slp, horg_v, hslp_v, AffineGroup.conv_one, AffineGroup.conv_one] at h1
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [G.model_ad]
    rfl
  constructor
  · intro h
    apply Subtype.ext; apply Dual.ext; intro a
    have hs := congrArg (fun f : A →ₗ[K] Trunc K 2 => DualTest.slope K K (f a)) h
    rw [(hadj_calc a).2] at hs
    exact hs.trans (DualTest.slope_constant (x.val.lin a))
  · intro had
    apply LinearMap.ext; intro a
    apply trunc_two_ext_int
    · rw [(hadj_calc a).1]
      exact (AlgHom.commutes (DualTest.origin K K) (x.val.lin a)).symm
    · rw [(hadj_calc a).2, had]
      exact (DualTest.slope_constant (x.val.lin a)).symm

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- Dual-number characterization of `Ad(y) v = v` for an involution `y ∈ I(K)`:
`liePointInt G v` commutes with `base (Trunc K 2) y` iff `localAd y v = v`. -/
private theorem liePointInt_involution_stab_iff {y : G.Point K} (hy : y ^ 2 = 1) (v : G.lie) :
    liePointInt G v * base (Trunc K 2) y * (liePointInt G v)⁻¹ = base (Trunc K 2) y ↔
      localAd y v = v := by
  have hby_sq : base (Trunc K 2) y * base (Trunc K 2) y = 1 := by
    rw [← base_mul, ← sq, hy, base_one]
  have hby_inv : (base (Trunc K 2) y)⁻¹ = base (Trunc K 2) y := inv_eq_of_mul_eq_one_right hby_sq
  have hv_sq : liePointInt G v * liePointInt G v = 1 := by
    nth_rw 1 [← liePointInt_inv v]; exact inv_mul_cancel _
  have hcomm_iff : liePointInt G v * base (Trunc K 2) y * (liePointInt G v)⁻¹ = base (Trunc K 2) y ↔
      (conjugate y⁻¹).point (liePointInt G v) = liePointInt G v := by
    rw [conjugate_point, base_inv, inv_inv, liePointInt_inv, hby_inv]
    constructor
    · intro h
      have h1 : liePointInt G v * base (Trunc K 2) y = base (Trunc K 2) y * liePointInt G v := by
        calc liePointInt G v * base (Trunc K 2) y
            = (liePointInt G v * base (Trunc K 2) y * liePointInt G v) * liePointInt G v := by
              rw [mul_assoc, hv_sq, mul_one]
          _ = base (Trunc K 2) y * liePointInt G v := by rw [h]
      calc base (Trunc K 2) y * liePointInt G v * base (Trunc K 2) y
          = liePointInt G v * (base (Trunc K 2) y * base (Trunc K 2) y) := by
            rw [← h1, mul_assoc]
        _ = liePointInt G v := by rw [hby_sq, mul_one]
    · intro h
      have h1 : base (Trunc K 2) y * liePointInt G v = liePointInt G v * base (Trunc K 2) y := by
        calc base (Trunc K 2) y * liePointInt G v
            = (base (Trunc K 2) y * liePointInt G v * base (Trunc K 2) y) * base (Trunc K 2) y := by
              rw [mul_assoc, hby_sq, mul_one]
          _ = liePointInt G v * base (Trunc K 2) y := by rw [h]
      calc liePointInt G v * base (Trunc K 2) y * liePointInt G v
          = base (Trunc K 2) y * (liePointInt G v * liePointInt G v) := by
            rw [← h1, mul_assoc]
        _ = base (Trunc K 2) y := by rw [hv_sq, mul_one]
  rw [hcomm_iff]
  constructor
  · intro hconj
    apply Subtype.ext; apply Dual.ext; intro a
    have he := congrArg (fun p : G.Point (Trunc K 2) => p.eval a) hconj
    rw [Hom.point_eval] at he
    have hs := congrArg (DualTest.slope K K) he
    rw [liePointInt_slope, liePointInt_slope] at hs
    exact hs
  · intro hfix
    apply Point.ext; apply AlgHom.ext; intro a
    apply trunc_two_ext_int
    · rw [Hom.point_eval, liePointInt_origin, liePointInt_origin, (conjugate y⁻¹).counit a]
    · rw [Hom.point_eval, liePointInt_slope, liePointInt_slope]
      exact congrArg (fun w : G.lie => w.val.lin a) hfix

/-- **Condition (2) of `thm:exponential`**: `E` is an equivariant isomorphism of varieties
`N ≃ I` (i.e., there exists a `G`-equivariant `K`-algebra isomorphism `e : G.Involutions ≃ₐ[K] G.Cone`
realizing `E` on `K`-points). -/
def ExpIsVarietyIso (red : G.Reductive) : Prop :=
  ∃ e : G.Involutions ≃ₐ[K] G.Cone,
    RationalIso (G.involutionAction red.smooth) (G.coneAction red.smooth) e ∧
    ∀ x : {v : G.lie // G.rsq v = 0},
      involutionEval (expPoint red x).1 (expPoint red x).2 =
        (coneEval x.1 x.2).comp e.toAlgHom

/-- **Condition (3) of `thm:exponential`**: for every `x ∈ N(K)` and every `t : K`,
`E_x(t) = E(t • x)` acts trivially on `ker(ad x)`. -/
def ExpActsTriviallyOnKerAd (red : G.Reductive) : Prop :=
  ∀ (x : {v : G.lie // G.rsq v = 0}) (v : G.lie),
    G.model.ad x.1 v = 0 →
      ∀ t : K, localAd (expPoint red ⟨t • x.1, rsq_smul_zero x.2 t⟩).1 v = v

/-- **Condition (1) of `thm:exponential`**: there exists a dominant `G`-equivariant rational map
in at least one direction between `N` and `I` (equivalently a `G`-equivariant `K`-algebra embedding
of `G.Involutions` into a `G`-stable nonzero localization of `G.Cone`, or vice versa). -/
def HasDominantEquivariantRationalMap (red : G.Reductive) : Prop :=
  (∃ (f : G.Involutions →ₐ[K] G.Cone),
      Function.Injective f ∧
      (G.involutionAction red.smooth).Equivariant (G.coneAction red.smooth) f) ∨
  (∃ (f : G.Cone →ₐ[K] G.Involutions),
      Function.Injective f ∧
      (G.coneAction red.smooth).Equivariant (G.involutionAction red.smooth) f) ∨
  (∃ (S : Submonoid G.Cone) (_ : 0 ∉ S)
      (hS : ∀ g : G.Point K, ∀ s ∈ S, (G.coneAction red.smooth).act g s ∈ S)
      (f : G.Involutions →ₐ[K] Localization S),
      Function.Injective f ∧
      ∀ g : G.Point K, ∀ b : G.Involutions,
        IsLocalization.map (Localization S) ((G.coneAction red.smooth).act g).toRingHom
          (fun s hs => hS g s hs) (f b) =
        f ((G.involutionAction red.smooth).act g b))

/-- **Lattice obstruction condition (part of `(4)` in `thm:exponential`)**:
for every flag pinning `(F, d)` of `G`, the cascade coroots `{d.coroot β | β ∈ d.cascade}` are
`𝔽₂`-linearly independent in `F.Y / 2 F.Y` (equivalently `ker (d.orbitPsi (ZMod 2)) = ⊥`, which
unconditionally forces every long negated root into `±d.cascade` and rules out a central `μ₂` from
any nonempty sub-sum of cascade coroots). -/
def CascadeCorootsMod2Indep (_red : G.Reductive) : Prop :=
  ∀ (F : G.Flag) (d : F.Data),
    LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce (d.coroot β.val))

/-- **UNCONDITIONAL proof of `(2) ⇒ (3)` in `thm:exponential` (`baseline/cohomology.tex`
L2075–2077)**: an equivariant variety isomorphism `e : k[I] ≃ₐ[K] k[N]` realizing `E` identifies
the scheme-theoretic stabilizers `C_{E(t • x)} = C_{t • x}` over `K[ε]/(ε²)`, proving that `E_x(t)`
acts trivially on `ker(ad x)` for every `x ∈ N(K)` and every `t : K`! -/
theorem expIsVarietyIso_implies_actsTrivially (red : G.Reductive) :
    ExpIsVarietyIso red → ExpActsTriviallyOnKerAd red := by
  rintro ⟨e, heq, hev⟩ x v had t
  by_cases ht : t = 0
  · subst ht
    have h0 : (⟨(0 : K) • x.1, rsq_smul_zero x.2 0⟩ : {v : G.lie // G.rsq v = 0}) =
        ⟨0, G.local_rsq_zero⟩ := Subtype.ext (zero_smul K x.1)
    rw [h0, expPoint_zero, localAd_one]
  · set xt : {v : G.lie // G.rsq v = 0} := ⟨t • x.1, rsq_smul_zero x.2 t⟩
    set yt : {g : G.Point K // g ^ 2 = 1} := expPoint red xt
    have had_t : G.model.ad xt.1 v = 0 := by
      apply Subtype.ext
      rw [G.model_ad]
      have hx0 : x.1.val * v.val + v.val * x.1.val = 0 := by
        have := congrArg Subtype.val had
        rwa [G.model_ad] at this
      change (t • x.1.val) * v.val + v.val * (t • x.1.val) = 0
      rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hx0, smul_zero]
    -- `liePointInt G v` lies in the scheme stabilizer `C_{xt}(Trunc K 2)` by `cone_stabilizer_test`.
    have hmem_cone : liePointInt G v ∈
        ((G.coneAction red.smooth).schemeStabilizer (coneEval xt.1 xt.2)).points (Trunc K 2) :=
      (cone_stabilizer_test red.smooth xt.1 xt.2 (liePointInt G v)).mpr
        ((liePointInt_cone_stab_iff xt.1 v).mpr had_t)
    -- Transport membership along the `G`-equivariant isomorphism `e`!
    have hmem_inv : liePointInt G v ∈
        ((G.involutionAction red.smooth).schemeStabilizer
          (involutionEval yt.1 yt.2)).points (Trunc K 2) := by
      change (G.involutionAction red.smooth).point
          ((Algebra.ofId K (Trunc K 2)).comp (involutionEval yt.1 yt.2)) (liePointInt G v)⁻¹ =
        (Algebra.ofId K (Trunc K 2)).comp (involutionEval yt.1 yt.2)
      rw [hev xt, ← AlgHom.comp_assoc, ← heq.forward]
      have hcone_eq : (G.coneAction red.smooth).point
          ((Algebra.ofId K (Trunc K 2)).comp (coneEval xt.1 xt.2)) (liePointInt G v)⁻¹ =
          (Algebra.ofId K (Trunc K 2)).comp (coneEval xt.1 xt.2) := hmem_cone
      rw [hcone_eq]
    have hstab_y := (involution_stabilizer_test yt.1 yt.2 red.smooth (liePointInt G v)).mp hmem_inv
    exact (liePointInt_involution_stab_iff yt.2 v).mp hstab_y

/-- **UNCONDITIONAL proof of `(2) ⇒ (1)` in `thm:exponential`**: an equivariant variety
isomorphism `E : N ≃ I` is in particular a dominant equivariant rational map. -/
theorem expIsVarietyIso_implies_dominantRational (red : G.Reductive) :
    ExpIsVarietyIso red → HasDominantEquivariantRationalMap red := by
  rintro ⟨e, heq, _⟩
  exact Or.inl ⟨e.toAlgHom, e.injective, heq.forward⟩

/-- **Explicit named `Prop` bridge for the Dynkin-diagram & derived-cover classification in
`thm:exponential`** (`baseline/cohomology.tex` L2042–2075):
isolates the remaining classification/scheme-cover arguments not yet in Mathlib/`CharTwo`:
1. `dominant_to_coroot_indep`: a dominant equivariant rational map between `N` and `I` gives
   an inclusion of open Borel stabilizer Lie algebras, forcing `CascadeCorootsMod2Indep red`.
2. `actsTrivially_to_coroot_indep`: Condition (3) forces `Lie(B ∩ C_X) ∩ Lie U = 0`, hence
   `CascadeCorootsMod2Indep red`.
3. `coroot_indep_iff_typeAC_etale`: the root-system classification equating
   `CascadeCorootsMod2Indep red` (every long negated root in `±cascade` and no central `μ₂` from
   cascade-coroot sums) with a type-`A/C` classification predicate `TypeACEtaleCover`, together
   with the simply-connected cover lifting `x ↦ 1 + x` to `ExpIsVarietyIso red`. -/
structure ExponentialClassificationBridge (red : G.Reductive) (TypeACEtaleCover : Prop) : Prop where
  dominant_to_coroot_indep : HasDominantEquivariantRationalMap red → CascadeCorootsMod2Indep red
  actsTrivially_to_coroot_indep : ExpActsTriviallyOnKerAd red → CascadeCorootsMod2Indep red
  coroot_indep_to_typeAC : CascadeCorootsMod2Indep red → TypeACEtaleCover
  typeAC_to_varietyIso : TypeACEtaleCover → ExpIsVarietyIso red

/-- **Packaged 4-way equivalence of Theorem `thm:exponential`** (`baseline/cohomology.tex`
L328–336): combines our unconditional `(2) ⇒ (3)` and `(2) ⇒ (1)` proofs with
`ExponentialClassificationBridge` to yield `(1) ↔ (2) ↔ (3) ↔ (4)`. -/
theorem thm_exponential_four_way (red : G.Reductive) (TypeACEtaleCover : Prop)
    (hbridge : ExponentialClassificationBridge red TypeACEtaleCover) :
    List.TFAE
      [ HasDominantEquivariantRationalMap red,
        ExpIsVarietyIso red,
        ExpActsTriviallyOnKerAd red,
        TypeACEtaleCover ] := by
  tfae_have 1 → 4 := fun h => hbridge.coroot_indep_to_typeAC (hbridge.dominant_to_coroot_indep h)
  tfae_have 4 → 2 := hbridge.typeAC_to_varietyIso
  tfae_have 2 → 3 := expIsVarietyIso_implies_actsTrivially red
  tfae_have 3 → 4 := fun h => hbridge.coroot_indep_to_typeAC (hbridge.actsTrivially_to_coroot_indep h)
  tfae_have 2 → 1 := expIsVarietyIso_implies_dominantRational red
  tfae_finish

end FourWayEquivalence

end
end CharTwo.Extension.Integration

#print axioms CharTwo.Extension.Integration.expEquiv
#print axioms CharTwo.Extension.Integration.expPoint_pullback_eq_splitting
#print axioms CharTwo.Extension.Integration.frob_line_exp
#print axioms CharTwo.Extension.Integration.frob_line_psi
#print axioms CharTwo.Extension.Integration.frobExpRingHom_comp_frobPsiRingHom
#print axioms CharTwo.Extension.Integration.expPoint_equivariant
#print axioms CharTwo.Extension.Integration.psiPoint_one
#print axioms CharTwo.Extension.Integration.expPoint_zero
#print axioms CharTwo.Extension.Integration.stabilizer_expPoint_eq
#print axioms CharTwo.Extension.Integration.expPoint_commutes_iso
#print axioms CharTwo.Extension.Integration.expPoint_commutes_centralIsogeny
#print axioms CharTwo.Extension.Integration.expPoint_commutes_levi
#print axioms CharTwo.Extension.Integration.expPoint_X_eq_yStar
#print axioms CharTwo.Extension.Integration.expPoint_line_X
#print axioms CharTwo.Extension.Integration.expPoint_line_X_add
#print axioms CharTwo.Extension.Integration.expPoint_line_injective
#print axioms CharTwo.Extension.Integration.lem_rigid_at_X
#print axioms CharTwo.Extension.Integration.expPoint_unique_on_open_orbit
#print axioms CharTwo.Extension.Integration.coroot_indep_cascade_sum_ne_zero_mod2
#print axioms CharTwo.Extension.Integration.coroot_indep_eta_not_even
#print axioms CharTwo.Extension.Integration.coroot_indep_no_long_weightNeg4
#print axioms CharTwo.Extension.Integration.matrix_one_add_det_one
#print axioms CharTwo.Extension.Integration.matrix_trace_zero_of_sq_zero
#print axioms CharTwo.Extension.Integration.matrix_one_add_symplectic
#print axioms CharTwo.Extension.Integration.matrix_one_add_commute_iff
#print axioms CharTwo.Extension.Integration.sl2_involutions_equiv_cone
#print axioms CharTwo.Extension.Integration.pgl2_involutions_not_iso_cone
#print axioms CharTwo.Extension.Integration.pgl2_condition3_fails
#print axioms CharTwo.Extension.Integration.expIsVarietyIso_implies_actsTrivially
#print axioms CharTwo.Extension.Integration.expIsVarietyIso_implies_dominantRational
#print axioms CharTwo.Extension.Integration.thm_exponential_four_way
