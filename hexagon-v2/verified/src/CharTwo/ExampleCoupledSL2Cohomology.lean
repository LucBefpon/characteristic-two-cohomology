import CharTwo.ExampleCoupledKunneth
import CharTwo.ExampleCoupledSL2Prod
import CharTwo.ExampleCoupledEven4
import CharTwo.SymbolSLCohomology
import CharTwo.DerivedMaps

/-!
# Inversion Tate algebra and first-kernel cohomology of SL₂ × SL₂

Using the Künneth isomorphism and the product polynomial family of
involutions, we identify `T_{SL₂ × SL₂}`, `GrT_{SL₂ × SL₂}`,
`FirstExt_{SL₂ × SL₂}`, and `H_{SL₂ × SL₂}` with `K[u₁, v₁, u₂, v₂]`
in degree one, together with naturality along the two factor projections.
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup MvPolynomial Symbol Local Local.Pairs Algebra.TensorProduct

variable (K : Type) [Field K]

/-- Map `K[u₁, v₁, u₂, v₂] → SL2.Coord K ⊗ SL2.Coord K` sending the variables
to the four off-diagonal matrix entries `b₁, c₁, b₂, c₂`. -/
def bcS2 : P4 K →ₐ[K] A2 K :=
  MvPolynomial.aeval ![b1 K, c1 K, b2 K, c2 K]

@[simp] theorem bcS2_u1 : bcS2 K (u1 K) = b1 K := MvPolynomial.aeval_X _ 0
@[simp] theorem bcS2_v1 : bcS2 K (v1 K) = c1 K := MvPolynomial.aeval_X _ 1
@[simp] theorem bcS2_u2 : bcS2 K (u2 K) = b2 K := MvPolynomial.aeval_X _ 2
@[simp] theorem bcS2_v2 : bcS2 K (v2 K) = c2 K := MvPolynomial.aeval_X _ 3

theorem bcS2_emb1 (p : SL2.P K) :
    bcS2 K (MvPolynomial.aeval ![u1 K, v1 K] p) = SL2.bc K p ⊗ₜ[K] (1 : SL2.Coord K) := by
  have h : (bcS2 K).comp (MvPolynomial.aeval ![u1 K, v1 K]) =
      (includeLeft (R := K) (S := K) (A := SL2.Coord K) (B := SL2.Coord K)).comp (SL2.bc K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [SL2.bc_X, u1, b1, x1]; rfl
    · simp [SL2.bc_X, v1, c1, x1]; rfl
  exact DFunLike.congr_fun h p

theorem bcS2_emb2 (q : SL2.P K) :
    bcS2 K (MvPolynomial.aeval ![u2 K, v2 K] q) = (1 : SL2.Coord K) ⊗ₜ[K] SL2.bc K q := by
  have h : (bcS2 K).comp (MvPolynomial.aeval ![u2 K, v2 K]) =
      (includeRight (R := K) (A := SL2.Coord K) (B := SL2.Coord K)).comp (SL2.bc K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [SL2.bc_X, u2, b2, x2]; rfl
    · simp [SL2.bc_X, v2, c2, x2]; rfl
  exact DFunLike.congr_fun h q

theorem bcS2_polyTensor (p q : SL2.P K) :
    bcS2 K (polyTensorEquiv K (p ⊗ₜ[K] q)) = SL2.bc K p ⊗ₜ[K] SL2.bc K q := by
  rw [polyTensorEquiv_tmul, map_mul, bcS2_emb1, bcS2_emb2, tmul_mul_tmul _ _ _ _, mul_one, one_mul]

theorem bcS2_origin (p : P4 K) (hp : p ∈ O4 K) : bcS2 K p ∈ (S2 K).m := by
  have h : (S2 K).ε (bcS2 K p) = constantCoeff p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, ← C_eq_algebraMap,
        constantCoeff_C, Algebra.algebraMap_self_apply]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      have hi : (S2 K).ε (bcS2 K (X i)) = 0 := by
        fin_cases i
        · rw [bcS2, aeval_X]
          change (S2 K).ε (SL2.b K ⊗ₜ[K] (1 : SL2.Coord K)) = 0
          rw [prodGroup_counit_tmul, map_one, mul_one]; exact ((SL2.group K).mem_m _).mp (SL2.off_mem K 0)
        · rw [bcS2, aeval_X]
          change (S2 K).ε (SL2.c K ⊗ₜ[K] (1 : SL2.Coord K)) = 0
          rw [prodGroup_counit_tmul, map_one, mul_one]; exact ((SL2.group K).mem_m _).mp (SL2.off_mem K 1)
        · rw [bcS2, aeval_X]
          change (S2 K).ε ((1 : SL2.Coord K) ⊗ₜ[K] SL2.b K) = 0
          rw [prodGroup_counit_tmul, map_one, one_mul]; exact ((SL2.group K).mem_m _).mp (SL2.off_mem K 0)
        · rw [bcS2, aeval_X]
          change (S2 K).ε ((1 : SL2.Coord K) ⊗ₜ[K] SL2.c K) = 0
          rw [prodGroup_counit_tmul, map_one, one_mul]; exact ((SL2.group K).mem_m _).mp (SL2.off_mem K 1)
      rw [map_mul, map_mul, hi, map_mul, constantCoeff_X, mul_zero, mul_zero]
  exact h.trans (RingHom.mem_ker.mp hp)

theorem bcS2_order {n : ℕ} {p : P4 K} (hp : p ∈ O4 K ^ n) : bcS2 K p ∈ (S2 K).m ^ n := by
  let f : P4 K →+* A2 K :=
    { toFun := bcS2 K
      map_one' := (bcS2 K).map_one
      map_mul' := (bcS2 K).map_mul
      map_zero' := (bcS2 K).map_zero
      map_add' := (bcS2 K).map_add }
  exact map_pow_mem (m := O4 K) (n := (S2 K).m) f (fun x hx => bcS2_origin K x hx) hp

theorem double4_reflect {n : ℕ} {p : P4 K} (h : double (Fin 4) K p ∈ O4 K ^ (2 * n)) :
    p ∈ O4 K ^ n := by
  apply mem_origin_pow.mpr
  intro m hm
  have ht := mem_origin_pow.mp h (m + m)
    (mem_support_iff.mpr (by rw [double_coeff]; exact mem_support_iff.mp hm))
  rw [map_add] at ht
  omega

variable [CharP K 2]

theorem sigma_bcS2 (p : P4 K) : (S2 K).σ (bcS2 K p) = bcS2 K p := by
  have h : (S2 K).σ.comp (bcS2 K) = bcS2 K := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    fin_cases i
    · rw [bcS2, aeval_X]
      change (S2 K).σ (SL2.b K ⊗ₜ[K] (1 : SL2.Coord K)) = SL2.b K ⊗ₜ[K] 1
      rw [prodGroup_sigma_tmul, SL2.σ_b, map_one]
    · rw [bcS2, aeval_X]
      change (S2 K).σ (SL2.c K ⊗ₜ[K] (1 : SL2.Coord K)) = SL2.c K ⊗ₜ[K] 1
      rw [prodGroup_sigma_tmul, SL2.σ_c, map_one]
    · rw [bcS2, aeval_X]
      change (S2 K).σ ((1 : SL2.Coord K) ⊗ₜ[K] SL2.b K) = 1 ⊗ₜ[K] SL2.b K
      rw [prodGroup_sigma_tmul, map_one, SL2.σ_b]
    · rw [bcS2, aeval_X]
      change (S2 K).σ ((1 : SL2.Coord K) ⊗ₜ[K] SL2.c K) = 1 ⊗ₜ[K] SL2.c K
      rw [prodGroup_sigma_tmul, map_one, SL2.σ_c]
  exact DFunLike.congr_fun h p

def fixedPolyS2 (p : P4 K) : Frontier.Tate.fixedRing (S2 K).σ.toRingHom :=
  ⟨bcS2 K p, sigma_bcS2 K p⟩

/-- Inversion Tate algebra of `SL₂ × SL₂` as `K[u₁, v₁, u₂, v₂]`. -/
def tateS2 : P4 K ≃ₐ[K] (S2 K).T :=
  (polyTensorEquiv K).symm.trans
    ((Algebra.TensorProduct.congr (SL2.tate K) (SL2.tate K)).trans
      (kunneth (SL2.group K) (SL2.group K)))

theorem tateS2_apply (p : P4 K) :
    tateS2 K p = cls (S2 K).σ.toRingHom (fixedPolyS2 K p) := by
  have ht (t : SL2.P K ⊗[K] SL2.P K) :
      tateS2 K (polyTensorEquiv K t) =
        cls (S2 K).σ.toRingHom (fixedPolyS2 K (polyTensorEquiv K t)) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, ← map_add]
      apply congrArg (cls _)
      exact Subtype.ext (map_add (bcS2 K) _ _).symm
    | tmul a b =>
      rw [tateS2, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
      change kunnethMap (SL2.group K) (SL2.group K)
        (cls (SL2.group K).σ.toRingHom (SL2.fixedPoly K a) ⊗ₜ[K]
          cls (SL2.group K).σ.toRingHom (SL2.fixedPoly K b)) = _
      rw [kunnethMap_tmul]
      apply congrArg (cls _)
      exact Subtype.ext (bcS2_polyTensor K a b).symm
  simpa only [AlgEquiv.apply_symm_apply] using ht ((polyTensorEquiv K).symm p)

/-- Product polynomial family of involutions detecting orders on `SL₂ × SL₂`. -/
def familyS2 : A2 K →ₐ[K] P4 K :=
  productMap
    ((MvPolynomial.aeval ![u1 K, v1 K]).comp (SL2.evaluate K (SL2.family K)))
    ((MvPolynomial.aeval ![u2 K, v2 K]).comp (SL2.evaluate K (SL2.family K)))

theorem familyS2_fixed (x : A2 K) : familyS2 K ((S2 K).σ x) = familyS2 K x := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | tmul a b =>
    rw [prodGroup_sigma_tmul, familyS2, productMap_apply_tmul, productMap_apply_tmul,
      AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      SL2.family_fixed, SL2.family_fixed]

theorem familyS2_bcS2 (p : P4 K) : familyS2 K (bcS2 K p) = double (Fin 4) K p := by
  have h : (familyS2 K).comp (bcS2 K) = double (Fin 4) K := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, double_X]
    fin_cases i
    · rw [bcS2, aeval_X]; change familyS2 K (b1 K) = u1 K ^ 2
      rw [b1, x1, familyS2, productMap_apply_tmul, map_one, mul_one, AlgHom.comp_apply,
        SL2.eval_entry]; simp [SL2.family, SL2.matrix, u1]
    · rw [bcS2, aeval_X]; change familyS2 K (c1 K) = v1 K ^ 2
      rw [c1, x1, familyS2, productMap_apply_tmul, map_one, mul_one, AlgHom.comp_apply,
        SL2.eval_entry]; simp [SL2.family, SL2.matrix, v1]
    · rw [bcS2, aeval_X]; change familyS2 K (b2 K) = u2 K ^ 2
      rw [b2, x2, familyS2, productMap_apply_tmul, map_one, one_mul, AlgHom.comp_apply,
        SL2.eval_entry]; simp [SL2.family, SL2.matrix, u2]
    · rw [bcS2, aeval_X]; change familyS2 K (c2 K) = v2 K ^ 2
      rw [c2, x2, familyS2, productMap_apply_tmul, map_one, one_mul, AlgHom.comp_apply,
        SL2.eval_entry]; simp [SL2.family, SL2.matrix, v2]
  exact DFunLike.congr_fun h p

omit [CharP K 2] in
private theorem emb1_origin_sq (p : SL2.P K) (hp : p ∈ SL2.O K ^ 2) :
    MvPolynomial.aeval ![u1 K, v1 K] p ∈ O4 K ^ 2 := by
  refine map_pow_mem (MvPolynomial.aeval ![u1 K, v1 K]).toRingHom ?_ hp
  intro q hq
  have h : constantCoeff (MvPolynomial.aeval ![u1 K, v1 K] q) = constantCoeff q := by
    clear hq
    induction q using MvPolynomial.induction_on with
    | C r => rw [aeval_C, ← C_eq_algebraMap, constantCoeff_C, constantCoeff_C]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i _ =>
      rw [map_mul, map_mul, map_mul, aeval_X, constantCoeff_X, mul_zero]
      fin_cases i <;> simp [u1, v1]
  exact RingHom.mem_ker.mpr (h.trans (RingHom.mem_ker.mp hq))

omit [CharP K 2] in
private theorem emb2_origin_sq (p : SL2.P K) (hp : p ∈ SL2.O K ^ 2) :
    MvPolynomial.aeval ![u2 K, v2 K] p ∈ O4 K ^ 2 := by
  refine map_pow_mem (MvPolynomial.aeval ![u2 K, v2 K]).toRingHom ?_ hp
  intro q hq
  have h : constantCoeff (MvPolynomial.aeval ![u2 K, v2 K] q) = constantCoeff q := by
    clear hq
    induction q using MvPolynomial.induction_on with
    | C r => rw [aeval_C, ← C_eq_algebraMap, constantCoeff_C, constantCoeff_C]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i _ =>
      rw [map_mul, map_mul, map_mul, aeval_X, constantCoeff_X, mul_zero]
      fin_cases i <;> simp [u2, v2]
  exact RingHom.mem_ker.mpr (h.trans (RingHom.mem_ker.mp hq))

theorem familyS2_order {n : ℕ} {z : A2 K} (hz : z ∈ (S2 K).m ^ n) :
    familyS2 K z ∈ O4 K ^ (2 * n) := by
  rw [pow_mul]
  refine map_pow_mem (familyS2 K).toRingHom ?_ hz
  let π := Ideal.Quotient.mkₐ K (O4 K ^ 2)
  have hclose (i j : Fin 2) :
      SL2.family K i j - (1 : SL2.Mat (SL2.P K)) i j ∈ SL2.O K ^ 2 := by
    have hxy : (X 0 * X 1 : SL2.P K) ∈ SL2.O K ^ 2 :=
      homogeneous_origin ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
    unfold SL2.family
    apply SL2.matrix_close
    · rwa [add_sub_cancel_left]
    · exact Ideal.pow_mem_pow (X_origin _) _
    · exact Ideal.pow_mem_pow (X_origin _) _
    · rwa [add_sub_cancel_left]
  have hq : π.comp (familyS2 K) = (Algebra.ofId K (P4 K ⧸ O4 K ^ 2)).comp (S2 K).ε := by
    apply hom_ext_S2
    · rintro ⟨i, j⟩
      rw [AlgHom.comp_apply, AlgHom.comp_apply, x1, familyS2, productMap_apply_tmul, map_one,
        mul_one, AlgHom.comp_apply, SL2.eval_entry, prodGroup_counit_tmul, map_one, mul_one,
        SL2.counit]
      have hd : MvPolynomial.aeval ![u1 K, v1 K] (SL2.family K i j) -
          MvPolynomial.aeval ![u1 K, v1 K] ((1 : SL2.Mat (SL2.P K)) i j) ∈ O4 K ^ 2 := by
        rw [← map_sub]; exact emb1_origin_sq K _ (hclose i j)
      have heq := Ideal.Quotient.eq.mpr hd
      change π (MvPolynomial.aeval ![u1 K, v1 K] (SL2.family K i j)) =
        π (MvPolynomial.aeval ![u1 K, v1 K] ((1 : SL2.Mat (SL2.P K)) i j)) at heq
      rw [heq]
      fin_cases i <;> fin_cases j <;> simp
    · rintro ⟨i, j⟩
      rw [AlgHom.comp_apply, AlgHom.comp_apply, x2, familyS2, productMap_apply_tmul, map_one,
        one_mul, AlgHom.comp_apply, SL2.eval_entry, prodGroup_counit_tmul, map_one, one_mul,
        SL2.counit]
      have hd : MvPolynomial.aeval ![u2 K, v2 K] (SL2.family K i j) -
          MvPolynomial.aeval ![u2 K, v2 K] ((1 : SL2.Mat (SL2.P K)) i j) ∈ O4 K ^ 2 := by
        rw [← map_sub]; exact emb2_origin_sq K _ (hclose i j)
      have heq := Ideal.Quotient.eq.mpr hd
      change π (MvPolynomial.aeval ![u2 K, v2 K] (SL2.family K i j)) =
        π (MvPolynomial.aeval ![u2 K, v2 K] ((1 : SL2.Mat (SL2.P K)) i j)) at heq
      rw [heq]
      fin_cases i <;> fin_cases j <;> simp
  intro w hw
  have he := DFunLike.congr_fun hq w
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ((S2 K).mem_m _).mp hw, map_zero] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

theorem same_class_S2 {p : P4 K} {z : Frontier.Tate.fixedRing (S2 K).σ.toRingHom}
    (he : cls (S2 K).σ.toRingHom z = tateS2 K p) :
    familyS2 K z.val = double (Fin 4) K p := by
  rw [tateS2_apply, cls_eq_iff] at he
  obtain ⟨u, hu⟩ := he
  change u + (S2 K).σ u = z.val - bcS2 K p at hu
  rw [← familyS2_bcS2, ← sub_eq_zero, ← map_sub, ← hu, map_add, familyS2_fixed, twice K]

theorem tateS2_order (n : ℕ) (p : P4 K) :
    tateS2 K p ∈ (S2 K).F n ↔ p ∈ O4 K ^ n := by
  constructor
  · intro hp
    obtain ⟨z, hz, he⟩ := mem_F.mp hp
    apply double4_reflect K
    rw [← same_class_S2 K (z := z) he]
    exact familyS2_order K hz
  · intro hp
    exact ⟨fixedPolyS2 K p, bcS2_order K hp, (tateS2_apply K p).symm⟩

theorem tateS2_raises {n : ℕ} {p : P4 K} (hp : p ∈ O4 K ^ n) :
    tateS2 K p ∈ (S2 K).F n := (tateS2_order K n p).mpr hp

theorem reverse_order_S2 {n : ℕ} {x : (S2 K).T} (h : x ∈ (S2 K).F n) :
    (tateS2 K).symm x ∈ O4 K ^ n :=
  (tateS2_order K _ _).mp (by rw [AlgEquiv.apply_symm_apply]; exact h)

def partsS2 : OnPieces (S2 K).F (P4 K) where
  val n x _ := homogeneousComponent n ((tateS2 K).symm x)
  add _ _ _ _ _ := by rw [map_add, map_add]
  kill _ _ _ h := high_component (reverse_order_S2 K h)

theorem partS2_term {n : ℕ} {x : (S2 K).T} (h : x ∈ (S2 K).F n) :
    (partsS2 K).lift (term (S2 K).F n x h) = homogeneousComponent n ((tateS2 K).symm x) :=
  (partsS2 K).lift_term _ _ h

def readS2 : (S2 K).GrT →ₐ[K] P4 K where
  toRingHom := ringOfTerms (partsS2 K).lift (by
    rw [← term_one (S2 K).F (mem_zero _ _), partS2_term, map_one]
    exact hom_component_self (isHomogeneous_one _ _)) (by
    intro n m x y hx hy
    rw [term_mul, partS2_term, partS2_term, partS2_term, map_mul]
    exact leading_mul (reverse_order_S2 K hx) (reverse_order_S2 K hy))
  commutes' c := by
    change (partsS2 K).lift (algebraMap K (S2 K).GrT c) = _
    rw [gr_algebraMap, partS2_term, AlgEquiv.commutes, ← C_eq_algebraMap]
    exact hom_component_self (isHomogeneous_C _ _)

theorem readS2_term {n : ℕ} {x : (S2 K).T} (h : x ∈ (S2 K).F n) :
    readS2 K (term (S2 K).F n x h) = homogeneousComponent n ((tateS2 K).symm x) :=
  partS2_term K h

theorem readS2_proj (q : ℕ) (x : (S2 K).GrT) :
    readS2 K (proj (S2 K).F q x) = homogeneousComponent q (readS2 K x) := by
  induction x using gr_induction (S2 K).F with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hom n x hx =>
    rw [proj_term, readS2_term, hom_component (component_hom _ _)]
    split
    · exact readS2_term K hx
    · exact map_zero _

theorem readS2_injective : Function.Injective (readS2 K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨r, rfl⟩ := grMk_surjective _ x
  apply (grMk_eq_zero_iff _ _).mpr
  intro n
  have e := readS2_proj K n (grMk _ r)
  rw [proj_grMk, readS2_term, hx, map_zero] at e
  have h := remainder (reverse_order_S2 K (coeff_mem _ r n))
  rw [e, sub_zero] at h
  simpa only [AlgEquiv.apply_symm_apply] using tateS2_raises K h

theorem readS2_homogeneous {n : ℕ} {p : P4 K} (hp : p.IsHomogeneous n) :
    readS2 K (term (S2 K).F n (tateS2 K p) (tateS2_raises K (homogeneous_origin hp))) = p := by
  rw [readS2_term, AlgEquiv.symm_apply_apply, hom_component_self hp]

theorem readS2_surjective : Function.Surjective (readS2 K) := by
  intro p
  change p ∈ (readS2 K).range
  rw [← sum_homogeneousComponent p]
  exact sum_mem fun i _ => ⟨_, readS2_homogeneous K (component_hom i p)⟩

/-- Associated graded Tate algebra of `SL₂ × SL₂` as `K[u₁, v₁, u₂, v₂]` in degree one. -/
def gradedS2 : P4 K ≃ₐ[K] (S2 K).GrT :=
  (AlgEquiv.ofBijective (readS2 K) ⟨readS2_injective K, readS2_surjective K⟩).symm

theorem readS2_gradedS2 (p : P4 K) : readS2 K (gradedS2 K p) = p :=
  (gradedS2 K).symm_apply_apply _

theorem gradedS2_homogeneous {n : ℕ} {p : P4 K} (hp : p.IsHomogeneous n) :
    gradedS2 K p = term (S2 K).F n (tateS2 K p) (tateS2_raises K (homogeneous_origin hp)) :=
  readS2_injective K ((readS2_gradedS2 K p).trans (readS2_homogeneous K hp).symm)

theorem gradedS2_degree (n : ℕ) (p : P4 K) :
    gradedS2 K p ∈ grade K (S2 K).F n ↔ p.IsHomogeneous n := by
  rw [mem_grade]
  constructor
  · rintro ⟨x, hx, he⟩
    have h := congrArg (readS2 K) he
    rw [readS2_term, readS2_gradedS2] at h
    exact h ▸ component_hom _ _
  · intro hp
    exact ⟨_, _, (gradedS2_homogeneous K hp).symm⟩

attribute [local instance] finite_type_S2

/-- First-kernel self-Ext algebra of `SL₂ × SL₂` as `K[u₁, v₁, u₂, v₂]` in degree one. -/
def cohomologyS2 : P4 K ≃ₐ[K] (S2 K).FirstExt :=
  (gradedS2 K).trans (reductiveS2 K).maps.symbol

theorem cohomologyS2_degree (n : ℕ) (p : P4 K) :
    cohomologyS2 K p ∈ (S2 K).FirstExtq n ↔ p.IsHomogeneous n :=
  ((theoremA_S2 K).properties (reductiveS2 K).maps).symbol_graded n (gradedS2 K p) |>.trans
    (gradedS2_degree K n p)

/-- Normalized bar cup cohomology of `SL₂ × SL₂` as `K[u₁, v₁, u₂, v₂]` in degree one. -/
def cupS2 : P4 K ≃ₐ[K] (S2 K).H :=
  (cohomologyS2 K).trans (S2 K).barExt.symm

theorem cupS2_degree (n : ℕ) (p : P4 K) :
    cupS2 K p ∈ (S2 K).Hq n ↔ p.IsHomogeneous n := by
  have e : (S2 K).barExt (cupS2 K p) = cohomologyS2 K p :=
    (S2 K).barExt.apply_symm_apply _
  exact ((S2 K).barExt_mem_iff n _).symm.trans
    ((show _ ↔ _ from iff_of_eq (congrArg (fun y => y ∈ (S2 K).FirstExtq n) e)).trans
      (cohomologyS2_degree K n p))

theorem fstHom_pullT (p : SL2.P K) :
    (fstHom (SL2.group K) (SL2.group K)).pullT (SL2.tate K p) =
      tateS2 K (MvPolynomial.aeval ![u1 K, v1 K] p) := by
  have h1 : tateS2 K (polyTensorEquiv K (p ⊗ₜ[K] (1 : SL2.P K))) =
      (fstHom (SL2.group K) (SL2.group K)).pullT (SL2.tate K p) := by
    rw [tateS2, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    change kunneth (SL2.group K) (SL2.group K) (SL2.tate K p ⊗ₜ[K] SL2.tate K 1) = _
    rw [map_one, kunneth_tmul, map_one, mul_one]
  rw [← h1, polyTensorEquiv_tmul, map_one, mul_one]

theorem sndHom_pullT (p : SL2.P K) :
    (sndHom (SL2.group K) (SL2.group K)).pullT (SL2.tate K p) =
      tateS2 K (MvPolynomial.aeval ![u2 K, v2 K] p) := by
  have h1 : tateS2 K (polyTensorEquiv K ((1 : SL2.P K) ⊗ₜ[K] p)) =
      (sndHom (SL2.group K) (SL2.group K)).pullT (SL2.tate K p) := by
    rw [tateS2, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    change kunneth (SL2.group K) (SL2.group K) (SL2.tate K 1 ⊗ₜ[K] SL2.tate K p) = _
    rw [map_one, kunneth_tmul, map_one, one_mul]
  rw [← h1, polyTensorEquiv_tmul, map_one, one_mul]

theorem fstHom_pullGrT (p : SL2.P K) :
    (fstHom (SL2.group K) (SL2.group K)).pullGrT (SL2.graded K p) =
      gradedS2 K (MvPolynomial.aeval ![u1 K, v1 K] p) := by
  have h : (fstHom (SL2.group K) (SL2.group K)).pullGrT.comp (SL2.graded K).toAlgHom =
      (gradedS2 K).toAlgHom.comp (MvPolynomial.aeval ![u1 K, v1 K]) := by
    apply MvPolynomial.algHom_ext
    intro i
    change (fstHom (SL2.group K) (SL2.group K)).pullGrT (SL2.graded K (X i)) =
      gradedS2 K (MvPolynomial.aeval ![u1 K, v1 K] (X i))
    rw [SL2.graded_homogeneous K (isHomogeneous_X K i), Hom.pullGrT_term]
    have hx : (MvPolynomial.aeval ![u1 K, v1 K] (X i : SL2.P K)).IsHomogeneous 1 := by
      fin_cases i <;> simp [u1, v1, isHomogeneous_X]
    rw [gradedS2_homogeneous K hx]
    exact term_congr _ (fstHom_pullT K (X i))
  exact DFunLike.congr_fun h p

theorem sndHom_pullGrT (p : SL2.P K) :
    (sndHom (SL2.group K) (SL2.group K)).pullGrT (SL2.graded K p) =
      gradedS2 K (MvPolynomial.aeval ![u2 K, v2 K] p) := by
  have h : (sndHom (SL2.group K) (SL2.group K)).pullGrT.comp (SL2.graded K).toAlgHom =
      (gradedS2 K).toAlgHom.comp (MvPolynomial.aeval ![u2 K, v2 K]) := by
    apply MvPolynomial.algHom_ext
    intro i
    change (sndHom (SL2.group K) (SL2.group K)).pullGrT (SL2.graded K (X i)) =
      gradedS2 K (MvPolynomial.aeval ![u2 K, v2 K] (X i))
    rw [SL2.graded_homogeneous K (isHomogeneous_X K i), Hom.pullGrT_term]
    have hx : (MvPolynomial.aeval ![u2 K, v2 K] (X i : SL2.P K)).IsHomogeneous 1 := by
      fin_cases i <;> simp [u2, v2, isHomogeneous_X]
    rw [gradedS2_homogeneous K hx]
    exact term_congr _ (sndHom_pullT K (X i))
  exact DFunLike.congr_fun h p

private theorem pullExt_symbol_aux {A B : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (hG : G.Reductive) (hH : H.Reductive) (f : G.Hom H) (x : H.GrT) :
    f.pullExt (hH.maps.symbol x) = hG.maps.symbol (f.pullGrT x) :=
  ((derivedNatural hG hH f hG.maps hH.maps).symbol x).symm

theorem fstHom_pullExt (p : SL2.P K) :
    (fstHom (SL2.group K) (SL2.group K)).pullExt (SL2.cohomology K p) =
      cohomologyS2 K (MvPolynomial.aeval ![u1 K, v1 K] p) :=
  (pullExt_symbol_aux K (reductiveS2 K) (SL2.reductive K)
    (fstHom (SL2.group K) (SL2.group K)) (SL2.graded K p)).trans
    (congrArg (reductiveS2 K).maps.symbol (fstHom_pullGrT K p))

theorem sndHom_pullExt (p : SL2.P K) :
    (sndHom (SL2.group K) (SL2.group K)).pullExt (SL2.cohomology K p) =
      cohomologyS2 K (MvPolynomial.aeval ![u2 K, v2 K] p) :=
  (pullExt_symbol_aux K (reductiveS2 K) (SL2.reductive K)
    (sndHom (SL2.group K) (SL2.group K)) (SL2.graded K p)).trans
    (congrArg (reductiveS2 K).maps.symbol (sndHom_pullGrT K p))

end
end CharTwo.Coupled
