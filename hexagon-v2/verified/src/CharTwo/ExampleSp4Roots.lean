import CharTwo.ExampleSp4Flag
import CharTwo.ExampleSp4Lie
import CharTwo.SymbolPairData
import CharTwo.VertexOrbit

/-!
# Root datum `C₂`, cascade `{2ε₁, 2ε₂}`, and cascade element `X` for `Sp₄`

For the standard flag `stdFlag` (`F_A`) of `Sp₄` over an infinite characteristic-two
field `K`, and its `h₀`-conjugate `oppFlag` (`F_B = h₀ F_A h₀⁻¹`):
- The positive roots are `Φ⁺ = {α₁ = ε₁ - ε₂, α₂ = 2ε₂, α₁₂ = ε₁ + ε₂, α₂₁ = 2ε₁}`
  (`N = 4`), with coroots `![1, -1], ![0, 1], ![1, 1], ![1, 0]`.
- The longest element `w₀ = -id` is realized by `JPt K`, so `Γ = ⊤`, `r = 2`,
  `D = N + r = 6`.
- The cascade is `{2ε₁, 2ε₂}`, giving `η = ![1, 1]` and `twiceRho = ![3, 1]`.
- For the fundamental weights `ω₁ = ![1, 0]` and `ω₂ = ![1, 1]`:
  `degree (a • ω₁ + b • ω₂) = a + 2 * b` and
  `height (a • ω₁ + b • ω₂) = 3 * a + 4 * b`.
- The cascade nilpotent `X_lie` (`X eᵢ = fᵢ`, `X fᵢ = 0`, `Z_X = E₁₁ + E₃₃`) is
  a sum of nonzero negative cascade root vectors with `rsq X_lie = 0`, so
  `TheoremOrbit` (`stdData.orbits`) applies directly at `X_lie`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open AffineGroup CharTwo.Lattice Polynomial

def α₁ : Lattice 2 := ![1, -1]
def α₂ : Lattice 2 := ![0, 2]
def α₁₂ : Lattice 2 := ![1, 1]
def α₂₁ : Lattice 2 := ![2, 0]
def ω₁ : Lattice 2 := ![1, 0]
def ω₂ : Lattice 2 := ![1, 1]

def corootMap : Lattice 2 → Lattice 2 :=
  fun a =>
    if a = α₁ then ![1, -1]
    else if a = α₂ then ![0, 1]
    else if a = α₁₂ then ![1, 1]
    else ![1, 0]

def w0Equiv : Lattice 2 ≃ₗ[ℤ] Lattice 2 where
  toFun := fun x => -x
  invFun := fun x => -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  map_smul' := fun c x => (smul_neg c x).symm

theorem w0Equiv_apply (x : Lattice 2) : w0Equiv x = -x := rfl

section RootDatum
variable (K : Type) [Field K] [CharP K 2]

/-- Construct an element of `Lie(Sp₄)` from a matrix `M` satisfying `(M J)ᵀ = M J`. -/
def lieOfMat (M : Matrix (Fin 4) (Fin 4) K) (hM : M ∈ sp4 K) : (group K).lie :=
  (lieEquiv K).symm ⟨M, hM⟩

theorem lieEquiv_lieOfMat (M : Matrix (Fin 4) (Fin 4) K) (hM : M ∈ sp4 K) :
    (lieEquiv K (lieOfMat K M hM)).val = M :=
  congrArg Subtype.val ((lieEquiv K).apply_symm_apply _)

private def eMat2e1 : Matrix (Fin 4) (Fin 4) K := Matrix.single 0 1 1
private def eMat2e2 : Matrix (Fin 4) (Fin 4) K := Matrix.single 2 3 1
private def eMat1p2 : Matrix (Fin 4) (Fin 4) K := Matrix.single 0 3 1 + Matrix.single 2 1 1
private def eMat1m2 : Matrix (Fin 4) (Fin 4) K := Matrix.single 0 2 1 + Matrix.single 3 1 1
private def fMat2e1 : Matrix (Fin 4) (Fin 4) K := Matrix.single 1 0 1
private def fMat2e2 : Matrix (Fin 4) (Fin 4) K := Matrix.single 3 2 1

private theorem eMat2e1_mem : eMat2e1 K ∈ sp4 K := by
  change (eMat2e1 K).transpose * J K + J K * eMat2e1 K = 0
  rw [sympLie_iff_mul_J_symm]; ext i j
  simp only [Matrix.transpose_apply, mul_J_apply_alg K, eMat2e1, Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp [swap]

private theorem eMat2e2_mem : eMat2e2 K ∈ sp4 K := by
  change (eMat2e2 K).transpose * J K + J K * eMat2e2 K = 0
  rw [sympLie_iff_mul_J_symm]; ext i j
  simp only [Matrix.transpose_apply, mul_J_apply_alg K, eMat2e2, Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp [swap]

private theorem eMat1p2_mem : eMat1p2 K ∈ sp4 K := by
  change (eMat1p2 K).transpose * J K + J K * eMat1p2 K = 0
  rw [sympLie_iff_mul_J_symm]; ext i j
  simp only [Matrix.transpose_apply, mul_J_apply_alg K, eMat1p2, Matrix.add_apply,
    Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp [swap]

private theorem eMat1m2_mem : eMat1m2 K ∈ sp4 K := by
  change (eMat1m2 K).transpose * J K + J K * eMat1m2 K = 0
  rw [sympLie_iff_mul_J_symm]; ext i j
  simp only [Matrix.transpose_apply, mul_J_apply_alg K, eMat1m2, Matrix.add_apply,
    Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp [swap]

private theorem fMat2e1_mem : fMat2e1 K ∈ sp4 K := by
  change (fMat2e1 K).transpose * J K + J K * fMat2e1 K = 0
  rw [sympLie_iff_mul_J_symm]; ext i j
  simp only [Matrix.transpose_apply, mul_J_apply_alg K, fMat2e1, Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp [swap]

private theorem fMat2e2_mem : fMat2e2 K ∈ sp4 K := by
  change (fMat2e2 K).transpose * J K + J K * fMat2e2 K = 0
  rw [sympLie_iff_mul_J_symm]; ext i j
  simp only [Matrix.transpose_apply, mul_J_apply_alg K, fMat2e2, Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp [swap]

def eLie2e1 : (group K).lie := lieOfMat K (eMat2e1 K) (eMat2e1_mem K)
def eLie2e2 : (group K).lie := lieOfMat K (eMat2e2 K) (eMat2e2_mem K)
def eLie1p2 : (group K).lie := lieOfMat K (eMat1p2 K) (eMat1p2_mem K)
def eLie1m2 : (group K).lie := lieOfMat K (eMat1m2 K) (eMat1m2_mem K)
def fLie2e1 : (group K).lie := lieOfMat K (fMat2e1 K) (fMat2e1_mem K)
def fLie2e2 : (group K).lie := lieOfMat K (fMat2e2 K) (fMat2e2_mem K)

private theorem conj_torus_entry (v : (group K).lie) (t : TorusPoints K 2) (i j : Fin 4) :
    (lieEquiv K ((conjugate ((stdTorus K).τ t)⁻¹).tangent v)).val i j =
      (diagMat K t).val i i * (lieEquiv K v).val i j * (diagMat K t⁻¹).val j j := by
  rw [lie_conj_inv]
  have ht1 : points K K ((stdTorus K).τ t) = diagMat K t := Mat.ext (stdTorus_apply K t)
  have ht2 : points K K ((stdTorus K).τ t)⁻¹ = diagMat K t⁻¹ := by
    rw [← map_inv]; exact Mat.ext (stdTorus_apply K t⁻¹)
  change ((points K K ((stdTorus K).τ t)).val * (lieEquiv K v).val *
    (points K K ((stdTorus K).τ t)⁻¹).val) i j = _
  rw [ht1, ht2, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hki; rw [diagMat_apply, ite_eq_right (Ne.symm hki), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro r _ hrj; rw [diagMat_apply, ite_eq_right hrj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem mem_subgroupLie_of_curve [Infinite K]
    (γ : (group K).Point K[X])
    (hγ : ∀ s : K, Point.extend (atScalar K s) γ ∈ upperSubgroup K)
    (M : Matrix (Fin 4) (Fin 4) K) (hM : M ∈ sp4 K)
    (hdual : ∀ i j : Fin 4,
      Polynomial.aeval (DualTest.epsilon K) (γ.eval (entry K i j)) =
        DualTest.identityPlus M i j) :
    lieOfMat K M hM ∈ subgroupLie (upperSubgroup K) := by
  intro a ha
  have hγ_zero : γ.eval a = 0 := by
    apply Polynomial.funext; intro s
    rw [eval_zero, ← atScalar_apply K s]
    exact ha _ (hγ s)
  have hM' : M.transpose * J K + J K * M = 0 := hM
  let q : K[X] →ₐ[K] Symbol.Jets.Trunc K 2 := Polynomial.aeval (DualTest.epsilon K)
  have hd : Point.extend q γ = dualPoint K M hM' := by
    apply Point.ext
    apply hom_ext
    intro i j
    change q (γ.eval (entry K i j)) = evaluate K (dual M hM') (entry K i j)
    rw [eval_entry]
    exact hdual i j
  have heval0 : (dualPoint K M hM').eval a = 0 := by
    rw [← hd]; change q (γ.eval a) = 0; rw [hγ_zero, map_zero]
  have hslope := congrArg (DualTest.slope K K) heval0
  rw [map_zero] at hslope
  have hvec : (lieOfMat K M hM).val.lin a = (group K).vector (atMatrix K M hM') a := by
    have heq : (group K).model.atVector (lieOfMat K M hM) = atMatrix K M hM' := by
      apply jet_ext K
      intro i j _
      rw [Z, at_jet, atMatrix_zJet]
      exact congrFun (congrFun (lieEquiv_lieOfMat K M hM) i) (swap j)
    rw [← at_jet, heq, vector_apply]
  have hder := DualTest.slope_derives (dualPoint K M hM')
  rw [dual_origin K M hM'] at hder
  rw [hvec, atMatrix, (group K).vector_ofVector hder]
  exact hslope

private theorem upper_root_mem_subgroupLie [Infinite K] :
    eLie2e1 K ∈ subgroupLie (upperSubgroup K) ∧
    eLie2e2 K ∈ subgroupLie (upperSubgroup K) ∧
    eLie1p2 K ∈ subgroupLie (upperSubgroup K) ∧
    eLie1m2 K ∈ subgroupLie (upperSubgroup K) := by
  have make (c d e f : K[X])
      (hspec : ∀ s : K, Point.extend (atScalar K s)
        ((points K K[X]).symm (upperUniMat K c d e f)) ∈ upperSubgroup K)
      (M : Matrix (Fin 4) (Fin 4) K) (hM : M ∈ sp4 K)
      (hd : ∀ i j : Fin 4,
        Polynomial.aeval (DualTest.epsilon K) ((upperUniMat K c d e f).val i j) =
          DualTest.identityPlus M i j) :
      lieOfMat K M hM ∈ subgroupLie (upperSubgroup K) := by
    refine mem_subgroupLie_of_curve K ((points K K[X]).symm (upperUniMat K c d e f)) hspec M hM ?_
    intro i j
    rw [points_symm_eval]
    exact hd i j
  have hspec_all (c d e f : K[X]) (s : K) :
      Point.extend (atScalar K s)
        ((points K K[X]).symm (upperUniMat K c d e f)) ∈ upperSubgroup K := by
    intro i j hij
    change (atScalar K s) (((points K K[X]).symm (upperUniMat K c d e f)).eval (entry K i j)) = 0
    rw [points_symm_eval]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [upperUniMat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact make 0 X 0 0 (hspec_all 0 X 0 0) (eMat2e1 K) (eMat2e1_mem K) fun i j => by
      fin_cases i <;> fin_cases j <;> simp [upperUniMat, eMat2e1, DualTest.identityPlus]
  · exact make 0 0 X 0 (hspec_all 0 0 X 0) (eMat2e2 K) (eMat2e2_mem K) fun i j => by
      fin_cases i <;> fin_cases j <;> simp [upperUniMat, eMat2e2, DualTest.identityPlus]
  · exact make 0 0 0 X (hspec_all 0 0 0 X) (eMat1p2 K) (eMat1p2_mem K) fun i j => by
      fin_cases i <;> fin_cases j <;> simp [upperUniMat, eMat1p2, DualTest.identityPlus]
  · exact make X 0 0 0 (hspec_all X 0 0 0) (eMat1m2 K) (eMat1m2_mem K) fun i j => by
      fin_cases i <;> fin_cases j <;> simp [upperUniMat, eMat1m2, DualTest.identityPlus]

theorem positive_root_iff [Infinite K] (a : Lattice 2) :
    (stdFlag K).PositiveRoot a ↔ a ∈ ({α₁, α₂, α₁₂, α₂₁} : Finset (Lattice 2)) := by
  have hchar (t : TorusPoints K 2) :
      (diagMat K t).val 0 0 * (diagMat K t⁻¹).val 2 2 = (character α₁ t : K) ∧
      (diagMat K t).val 3 3 * (diagMat K t⁻¹).val 1 1 = (character α₁ t : K) ∧
      (diagMat K t).val 2 2 * (diagMat K t⁻¹).val 3 3 = (character α₂ t : K) ∧
      (diagMat K t).val 0 0 * (diagMat K t⁻¹).val 3 3 = (character α₁₂ t : K) ∧
      (diagMat K t).val 2 2 * (diagMat K t⁻¹).val 1 1 = (character α₁₂ t : K) ∧
      (diagMat K t).val 0 0 * (diagMat K t⁻¹).val 1 1 = (character α₂₁ t : K) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [diagMat_apply, character, Fin.prod_univ_two, α₁, α₂, α₁₂, α₂₁,
        zpow_neg, Pi.inv_apply, pow_two, mul_comm]
  constructor
  · rintro ⟨ha0, v, hvB, hv0, hconj⟩
    let M := (lieEquiv K v).val
    have hlow (i j : Fin 4) (hij : ord j < ord i) : M i j = 0 :=
      hvB (entry K i j) (fun b hb => hb i j hij)
    have hact (t : TorusPoints K 2) (i j : Fin 4) :
        (diagMat K t).val i i * M i j * (diagMat K t⁻¹).val j j = (character a t : K) * M i j := by
      have hc := congrArg (fun w => (lieEquiv K w).val i j) (hconj t)
      rw [conj_torus_entry, map_smul] at hc
      exact hc
    have hdiag (i : Fin 4) : M i i = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := Lattice.separate (K := K) ha0
      have h1 := hact t i i
      have hcancel : (diagMat K t).val i i * (diagMat K t⁻¹).val i i = 1 := by
        fin_cases i <;> simp [diagMat_apply, Pi.inv_apply]
      rw [mul_right_comm, hcancel, one_mul] at h1
      have hc1 : (character a t : K) = (character (0 : Lattice 2) t : K) := by
        have hm := mul_right_cancel₀ hne (h1.symm.trans (one_mul (M i i)).symm)
        simpa [character] using hm
      exact ht (Units.ext hc1)
    have hsymm : M 3 1 = M 0 2 ∧ M 2 1 = M 0 3 := by
      have hs := (sympLie_iff_mul_J_symm M).mp (lieEquiv K v).prop
      have h1 := congrFun (congrFun hs 3) 0
      have h2 := congrFun (congrFun hs 2) 0
      simp only [Matrix.transpose_apply, mul_J_apply_alg K, swap] at h1 h2
      exact ⟨h1.symm, h2.symm⟩
    have hne : M 0 2 ≠ 0 ∨ M 2 3 ≠ 0 ∨ M 0 3 ≠ 0 ∨ M 0 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hv0; apply (lieEquiv K).injective; apply Subtype.ext; ext i j
      rw [map_zero]
      fin_cases i <;> fin_cases j <;>
        simp [M, hdiag 0, hdiag 1, hdiag 2, hdiag 3,
          hlow 1 0 (by decide), hlow 2 0 (by decide), hlow 3 0 (by decide),
          hlow 1 2 (by decide), hlow 3 2 (by decide), hlow 1 3 (by decide),
          hsymm.1, hsymm.2, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
    have match_root (b : Lattice 2) (hb : ∀ t : TorusPoints K 2, (character a t : K) = character b t) :
        a = b := by
      by_contra hab
      obtain ⟨t, ht⟩ := Lattice.separate (K := K) hab
      exact ht (Units.ext (hb t))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hne with h02 | h23 | h03 | h01
    · left; refine match_root α₁ fun t => ?_
      have h1 := hact t 0 2; rw [mul_right_comm, (hchar t).1] at h1
      exact mul_right_cancel₀ h02 h1.symm
    · right; left; refine match_root α₂ fun t => ?_
      have h1 := hact t 2 3; rw [mul_right_comm, (hchar t).2.2.1] at h1
      exact mul_right_cancel₀ h23 h1.symm
    · right; right; left; refine match_root α₁₂ fun t => ?_
      have h1 := hact t 0 3; rw [mul_right_comm, (hchar t).2.2.2.1] at h1
      exact mul_right_cancel₀ h03 h1.symm
    · right; right; right; refine match_root α₂₁ fun t => ?_
      have h1 := hact t 0 1; rw [mul_right_comm, (hchar t).2.2.2.2.2] at h1
      exact mul_right_cancel₀ h01 h1.symm
  · intro ha
    have hmem := upper_root_mem_subgroupLie K
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · refine ⟨by intro h; have h0 := congrFun h 0; simp [α₁] at h0, eLie1m2 K, hmem.2.2.2,
        fun h => by
          have := congrArg (fun w => (lieEquiv K w).val 0 2) h
          rw [eLie1m2, lieEquiv_lieOfMat, map_zero] at this; simp [eMat1m2] at this,
        fun t => ?_⟩
      apply (lieEquiv K).injective; apply Subtype.ext; ext i j
      rw [conj_torus_entry, map_smul, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul,
        eLie1m2, lieEquiv_lieOfMat]
      fin_cases i <;> fin_cases j <;> simp [eMat1m2, (hchar t).1, (hchar t).2.1]
    · refine ⟨by intro h; have h1 := congrFun h 1; simp [α₂] at h1, eLie2e2 K, hmem.2.1,
        fun h => by
          have := congrArg (fun w => (lieEquiv K w).val 2 3) h
          rw [eLie2e2, lieEquiv_lieOfMat, map_zero] at this; simp [eMat2e2] at this,
        fun t => ?_⟩
      apply (lieEquiv K).injective; apply Subtype.ext; ext i j
      rw [conj_torus_entry, map_smul, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul,
        eLie2e2, lieEquiv_lieOfMat]
      fin_cases i <;> fin_cases j <;> simp [eMat2e2, (hchar t).2.2.1]
    · refine ⟨by intro h; have h0 := congrFun h 0; simp [α₁₂] at h0, eLie1p2 K, hmem.2.2.1,
        fun h => by
          have := congrArg (fun w => (lieEquiv K w).val 0 3) h
          rw [eLie1p2, lieEquiv_lieOfMat, map_zero] at this; simp [eMat1p2] at this,
        fun t => ?_⟩
      apply (lieEquiv K).injective; apply Subtype.ext; ext i j
      rw [conj_torus_entry, map_smul, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul,
        eLie1p2, lieEquiv_lieOfMat]
      fin_cases i <;> fin_cases j <;> simp [eMat1p2, (hchar t).2.2.2.1, (hchar t).2.2.2.2.1]
    · refine ⟨by intro h; have h0 := congrFun h 0; simp [α₂₁] at h0, eLie2e1 K, hmem.1,
        fun h => by
          have := congrArg (fun w => (lieEquiv K w).val 0 1) h
          rw [eLie2e1, lieEquiv_lieOfMat, map_zero] at this; simp [eMat2e1] at this,
        fun t => ?_⟩
      apply (lieEquiv K).injective; apply Subtype.ext; ext i j
      rw [conj_torus_entry, map_smul, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul,
        eLie2e1, lieEquiv_lieOfMat]
      fin_cases i <;> fin_cases j <;> simp [eMat2e1, (hchar t).2.2.2.2.2]

/-! ## Weyl reflections for the four coroots -/

private def s1Mat : Mat K :=
  ⟨!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0], by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K]
    fin_cases i <;> fin_cases j <;> simp [swap]⟩

private def s2Mat : Mat K :=
  ⟨!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0], by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K]
    fin_cases i <;> fin_cases j <;> simp [swap]⟩

private def s12Mat : Mat K :=
  ⟨!![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0], by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K]
    fin_cases i <;> fin_cases j <;> simp [swap]⟩

private def s21Mat : Mat K :=
  ⟨!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K]
    fin_cases i <;> fin_cases j <;> simp [swap]⟩

private theorem coroot_proof [Infinite K] (a : Lattice 2)
    (ha : a ∈ ({α₁, α₂, α₁₂, α₂₁} : Finset (Lattice 2))) :
    (stdFlag K).Coroot a (corootMap a) := by
  have hc1 : corootMap α₁ = ![1, -1] := by decide
  have hc2 : corootMap α₂ = ![0, 1] := by decide
  have hc12 : corootMap α₁₂ = ![1, 1] := by decide
  have hc21 : corootMap α₂₁ = ![1, 0] := by decide
  have inv_of_sq (M : Mat K) (hsq : M * M = 1) : M⁻¹ = M := inv_eq_of_mul_eq_one_right hsq
  have h1i : (s1Mat K)⁻¹ = s1Mat K := inv_of_sq _ (Mat.ext fun i j => by
    rw [Mat.mul_apply, Mat.coe_one, Matrix.one_apply]; fin_cases i <;> fin_cases j <;> simp [s1Mat])
  have h2i : (s2Mat K)⁻¹ = s2Mat K := inv_of_sq _ (Mat.ext fun i j => by
    rw [Mat.mul_apply, Mat.coe_one, Matrix.one_apply]; fin_cases i <;> fin_cases j <;> simp [s2Mat])
  have h12i : (s12Mat K)⁻¹ = s12Mat K := inv_of_sq _ (Mat.ext fun i j => by
    rw [Mat.mul_apply, Mat.coe_one, Matrix.one_apply]; fin_cases i <;> fin_cases j <;> simp [s12Mat])
  have h21i : (s21Mat K)⁻¹ = s21Mat K := inv_of_sq _ (Mat.ext fun i j => by
    rw [Mat.mul_apply, Mat.coe_one, Matrix.one_apply]; fin_cases i <;> fin_cases j <;> simp [s21Mat])
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · refine ⟨show Lattice.pair α₁ (corootMap α₁) = 2 by decide, (points K K).symm (s1Mat K), fun t => ?_⟩
    apply (points K K).injective; apply Mat.ext; intro i j
    rw [hc1, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, h1i]
    simp only [Mat.mul_apply, stdTorus_apply, diagMat_apply]
    fin_cases i <;> fin_cases j <;>
      simp [s1Mat, α₁, cocharacter, character, Fin.prod_univ_two, zpow_neg]
  · refine ⟨show Lattice.pair α₂ (corootMap α₂) = 2 by decide, (points K K).symm (s2Mat K), fun t => ?_⟩
    apply (points K K).injective; apply Mat.ext; intro i j
    rw [hc2, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, h2i]
    simp only [Mat.mul_apply, stdTorus_apply, diagMat_apply]
    fin_cases i <;> fin_cases j <;>
      simp [s2Mat, α₂, cocharacter, character, Fin.prod_univ_two, pow_two]
  · refine ⟨show Lattice.pair α₁₂ (corootMap α₁₂) = 2 by decide, (points K K).symm (s12Mat K), fun t => ?_⟩
    apply (points K K).injective; apply Mat.ext; intro i j
    rw [hc12, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, h12i]
    simp only [Mat.mul_apply, stdTorus_apply, diagMat_apply]
    fin_cases i <;> fin_cases j <;>
      simp [s12Mat, α₁₂, cocharacter, character, Fin.prod_univ_two]
  · refine ⟨show Lattice.pair α₂₁ (corootMap α₂₁) = 2 by decide, (points K K).symm (s21Mat K), fun t => ?_⟩
    apply (points K K).injective; apply Mat.ext; intro i j
    rw [hc21, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, h21i]
    simp only [Mat.mul_apply, stdTorus_apply, diagMat_apply]
    fin_cases i <;> fin_cases j <;>
      simp [s21Mat, α₂₁, cocharacter, character, Fin.prod_univ_two, pow_two]

private theorem longest_proof [Infinite K] : (stdFlag K).Longest w0Equiv := by
  refine ⟨JPt K, fun g => ?_, fun t => ?_⟩
  · have hmul : (JPt K)⁻¹ * ((JPt K)⁻¹ * g * JPt K) * JPt K = g := by
      have hinv := JPt_inv K
      have hsq : JPt K * JPt K = 1 := by
        calc JPt K * JPt K = (JPt K)⁻¹ * JPt K := by rw [hinv]
          _ = 1 := inv_mul_cancel _
      rw [hinv]
      calc JPt K * (JPt K * g * JPt K) * JPt K
          = (JPt K * JPt K) * g * (JPt K * JPt K) := by simp only [mul_assoc]
        _ = g := by rw [hsq, one_mul, mul_one]
    change g ∈ upperSubgroup K ↔ (JPt K)⁻¹ * g * JPt K ∈ lowerSubgroup K
    rw [lower_eq_comap, Subgroup.mem_comap, conjugate_point]
    change g ∈ upperSubgroup K ↔ (JPt K)⁻¹ * ((JPt K)⁻¹ * g * JPt K) * JPt K ∈ upperSubgroup K
    rw [hmul]
  · refine ⟨t⁻¹, ?_, fun a => ?_⟩
    · apply (points K K).injective; apply Mat.ext; intro i j
      rw [map_mul, map_mul, map_inv,
        show points K K (JPt K) = JMat K from MulEquiv.apply_symm_apply _ _, JMat_inv]
      simp only [Mat.mul_apply, stdTorus_apply, diagMat_apply, JMat]
      fin_cases i <;> fin_cases j <;> simp [J, Pi.inv_apply]
    · change character (w0Equiv a) t = character a t⁻¹
      rw [w0Equiv_apply]
      simp only [character, Fin.prod_univ_two, Pi.neg_apply, Pi.inv_apply, inv_zpow, zpow_neg]

private theorem cascade_proof :
    Cascade corootMap ({α₁, α₂, α₁₂, α₂₁} : Finset (Lattice 2)) {α₂₁, α₂} := by
  have hhigh1 : Highest ({α₁, α₂, α₁₂, α₂₁} : Finset (Lattice 2)) α₂₁ := by
    refine ⟨by simp, fun b hb hmem => ?_⟩
    let S : Finset (Lattice 2) := {α₁, α₂, α₁₂, α₂₁}
    have hnonneg : ∀ x : Lattice 2, x ∈ AddSubmonoid.closure (S : Set (Lattice 2)) →
        0 ≤ 2 * x 0 + x 1 := by
      intro x hx
      refine AddSubmonoid.closure_induction ?_ (by decide)
        (fun a b _ _ ha hb => by change 0 ≤ 2 * (a 0 + b 0) + (a 1 + b 1); omega) hx
      intro y hy
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> decide
    have h0 := hnonneg (b - α₂₁) hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exfalso; exact absurd h0 (by decide)
    · exfalso; exact absurd h0 (by decide)
    · exfalso; exact absurd h0 (by decide)
    · rfl
  have hfilt1 : ({α₁, α₂, α₁₂, α₂₁} : Finset (Lattice 2)).filter
      (fun b => pair b (corootMap α₂₁) = 0) = {α₂} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hp⟩
      · exfalso; exact absurd hp (by decide)
      · rfl
      · exfalso; exact absurd hp (by decide)
      · exfalso; exact absurd hp (by decide)
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by decide⟩
  have hhigh2 : Highest ({α₂} : Finset (Lattice 2)) α₂ :=
    ⟨Finset.mem_singleton_self _, fun b hb _ => Finset.mem_singleton.mp hb⟩
  have hfilt2 : ({α₂} : Finset (Lattice 2)).filter (fun b => pair b (corootMap α₂) = 0) = ∅ := by
    ext b; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl; decide
  have hstep2 : Cascade corootMap ({α₂} : Finset (Lattice 2)) {α₂} := by
    have hrest : Cascade corootMap
        (({α₂} : Finset (Lattice 2)).filter (fun b => pair b (corootMap α₂) = 0)) ∅ := by
      rw [hfilt2]; exact Cascade.empty
    simpa using Cascade.step hhigh2 hrest
  have hrest1 : Cascade corootMap
      (({α₁, α₂, α₁₂, α₂₁} : Finset (Lattice 2)).filter (fun b => pair b (corootMap α₂₁) = 0))
      {α₂} := by
    rw [hfilt1]; exact hstep2
  exact Cascade.step hhigh1 hrest1

/-- The `C₂` root datum on `stdFlag K`. -/
def stdData [Infinite K] : (stdFlag K).Data where
  roots := {α₁, α₂, α₁₂, α₂₁}
  positive a := (positive_root_iff K a).symm
  coroot := corootMap
  reflection := coroot_proof K
  w₀ := w0Equiv
  longest := longest_proof K
  cascade := {α₂₁, α₂}
  recursion := cascade_proof

/-- The transported `C₂` root datum on `oppFlag K = h₀ stdFlag h₀⁻¹`. -/
def oppData [Infinite K] : (oppFlag K).Data :=
  (h0Iso K).moveData (stdData K)

section Invariants
variable [Infinite K]

theorem stdData_N : (stdData K).N = 4 := by
  change ({α₁, α₂, α₁₂, α₂₁} : Finset (Lattice 2)).card = 4
  decide

theorem stdData_mem_Γ (x : Lattice 2) : x ∈ (stdData K).Γ := by
  rw [(stdData K).mem_Γ]
  change x = -(-x)
  exact (neg_neg x).symm

theorem stdData_r : (stdData K).r = 2 := by
  change Module.finrank ℤ (stdData K).Γ = 2
  have htop : (stdData K).Γ = ⊤ := eq_top_iff.mpr fun x _ => stdData_mem_Γ K x
  rw [htop, finrank_top, Module.finrank_fin_fun]

theorem stdData_D : (stdData K).D = 6 := by
  rw [Flag.Data.D, stdData_N, stdData_r]

theorem stdData_η : (stdData K).η = ![1, 1] := by
  change ∑ b ∈ ({α₂₁, α₂} : Finset (Lattice 2)), corootMap b = ![1, 1]
  have hne : α₂₁ ≠ α₂ := by decide
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  funext i; fin_cases i <;> decide

theorem stdData_twiceRho : (stdData K).twiceRho = ![3, 1] := by
  change ∑ b ∈ ({α₁, α₂, α₁₂, α₂₁} : Finset (Lattice 2)), corootMap b = ![3, 1]
  have h1 : α₁ ∉ ({α₂, α₁₂, α₂₁} : Finset (Lattice 2)) := by decide
  have h2 : α₂ ∉ ({α₁₂, α₂₁} : Finset (Lattice 2)) := by decide
  have h3 : α₁₂ ≠ α₂₁ := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert (by simp [h3]),
    Finset.sum_singleton]
  funext i; fin_cases i <;> decide

theorem stdData_degree_comb (a b : ℕ) :
    (stdData K).degree (a • ω₁ + b • ω₂) = (a : ℤ) + 2 * (b : ℤ) := by
  change Lattice.pair (a • ω₁ + b • ω₂) (stdData K).η = _
  rw [stdData_η, Lattice.pair, Fin.sum_univ_two]
  simp [ω₁, ω₂]; ring

theorem stdData_height_comb (a b : ℕ) :
    (stdData K).height (a • ω₁ + b • ω₂) = 3 * (a : ℤ) + 4 * (b : ℤ) := by
  change Lattice.pair (a • ω₁ + b • ω₂) (stdData K).twiceRho = _
  rw [stdData_twiceRho, Lattice.pair, Fin.sum_univ_two]
  simp [ω₁, ω₂]; ring

theorem oppData_degree_comb (a b : ℕ) :
    (oppData K).degree (a • ω₁ + b • ω₂) = (a : ℤ) + 2 * (b : ℤ) :=
  stdData_degree_comb K a b

theorem oppData_height_comb (a b : ℕ) :
    (oppData K).height (a • ω₁ + b • ω₂) = 3 * (a : ℤ) + 4 * (b : ℤ) :=
  stdData_height_comb K a b

theorem oppData_mem_Λ (a b : ℕ) : a • ω₁ + b • ω₂ ∈ (oppData K).Λ := by
  rw [(oppData K).mem_Λ]
  refine ⟨by change a • ω₁ + b • ω₂ = -(-(a • ω₁ + b • ω₂)); exact (neg_neg _).symm, fun r hr => ?_⟩
  change r ∈ ({α₁, α₂, α₁₂, α₂₁} : Finset (Lattice 2)) at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · change 0 ≤ Lattice.pair (a • ω₁ + b • ω₂) (corootMap α₁)
    rw [show corootMap α₁ = ![1, -1] by decide, Lattice.pair, Fin.sum_univ_two]
    simp [ω₁, ω₂]
  · change 0 ≤ Lattice.pair (a • ω₁ + b • ω₂) (corootMap α₂)
    rw [show corootMap α₂ = ![0, 1] by decide, Lattice.pair, Fin.sum_univ_two]
    simp [ω₁, ω₂]
  · change 0 ≤ Lattice.pair (a • ω₁ + b • ω₂) (corootMap α₁₂)
    rw [show corootMap α₁₂ = ![1, 1] by decide, Lattice.pair, Fin.sum_univ_two]
    simp [ω₁, ω₂]; omega
  · change 0 ≤ Lattice.pair (a • ω₁ + b • ω₂) (corootMap α₂₁)
    rw [show corootMap α₂₁ = ![1, 0] by decide, Lattice.pair, Fin.sum_univ_two]
    simp [ω₁, ω₂]; omega

end Invariants

/-! ## The cascade element `X` (`X eᵢ = fᵢ`, `X fᵢ = 0`) and `OrbitAt` -/

/-- The cascade element `X = E₁₀ + E₃₂ ∈ sp₄` (`X eᵢ = fᵢ`, `X fᵢ = 0`, `Z_X = E₁₁ + E₃₃`). -/
def X_lie : (group K).lie := fLie2e1 K + fLie2e2 K

theorem X_lie_val :
    (lieEquiv K (X_lie K)).val = Matrix.single 1 0 1 + Matrix.single 3 2 1 := by
  rw [X_lie, map_add, Submodule.coe_add, fLie2e1, fLie2e2, lieEquiv_lieOfMat, lieEquiv_lieOfMat]
  rfl

theorem X_rsq : (group K).rsq (X_lie K) = 0 := by
  apply (lieEquiv K).injective; apply Subtype.ext
  rw [lie_rsq, X_lie_val, map_zero]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply,
    Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem X_neg_cascade [Infinite K] :
    ∃ E : ↥(stdData K).cascade → (group K).lie,
      (stdData K).NegativeVectors E ∧ ∑ i, E i = X_lie K := by
  let E : ↥(stdData K).cascade → (group K).lie := fun i =>
    if i.val = α₂₁ then fLie2e1 K else fLie2e2 K
  refine ⟨E, fun i => ?_, ?_⟩
  · have hmem : i.val = α₂₁ ∨ i.val = α₂ := by
      have hi := i.prop
      change i.val ∈ ({α₂₁, α₂} : Finset (Lattice 2)) at hi
      simpa using hi
    rcases hmem with h1 | h2
    · have hE : E i = fLie2e1 K := by simp [E, h1]
      rw [hE, h1]
      refine ⟨fun hz => by
        have := congrArg (fun w => (lieEquiv K w).val 1 0) hz
        rw [fLie2e1, lieEquiv_lieOfMat, map_zero] at this; simp [fMat2e1] at this, fun t => ?_⟩
      apply (lieEquiv K).injective; apply Subtype.ext; ext a b
      change (lieEquiv K ((conjugate ((stdTorus K).τ t)⁻¹).tangent (fLie2e1 K))).val a b = _
      rw [conj_torus_entry, map_smul, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul,
        fLie2e1, lieEquiv_lieOfMat]
      fin_cases a <;> fin_cases b <;>
        simp [fMat2e1, diagMat_apply, character, Fin.prod_univ_two, α₂₁, zpow_neg,
          Pi.inv_apply, pow_two]
    · have hne : α₂ ≠ α₂₁ := by decide
      have hE : E i = fLie2e2 K := by simp [E, h2, hne]
      rw [hE, h2]
      refine ⟨fun hz => by
        have := congrArg (fun w => (lieEquiv K w).val 3 2) hz
        rw [fLie2e2, lieEquiv_lieOfMat, map_zero] at this; simp [fMat2e2] at this, fun t => ?_⟩
      apply (lieEquiv K).injective; apply Subtype.ext; ext a b
      change (lieEquiv K ((conjugate ((stdTorus K).τ t)⁻¹).tangent (fLie2e2 K))).val a b = _
      rw [conj_torus_entry, map_smul, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul,
        fLie2e2, lieEquiv_lieOfMat]
      fin_cases a <;> fin_cases b <;>
        simp [fMat2e2, diagMat_apply, character, Fin.prod_univ_two, α₂, zpow_neg,
          Pi.inv_apply, pow_two]
  · have hne : α₂₁ ≠ α₂ := by decide
    have hsum : ∑ i : ↥(stdData K).cascade, E i =
        ∑ a ∈ ({α₂₁, α₂} : Finset (Lattice 2)),
          (if a = α₂₁ then fLie2e1 K else fLie2e2 K) := by
      exact Finset.sum_coe_sort ({α₂₁, α₂} : Finset (Lattice 2))
        (fun a => if a = α₂₁ then fLie2e1 K else fLie2e2 K)
    rw [hsum, Finset.sum_insert (by simp [hne]), Finset.sum_singleton, ite_eq_left rfl,
      ite_eq_right hne.symm, X_lie]

/-- Over an algebraically closed field of characteristic two, the orbit theorem
`thm:orbit` gives the full `OrbitAt` row at `X_lie`. -/
theorem X_orbitAt [IsAlgClosed K] :
    ∃ (n : (group K).Point K) (hn : n ^ 2 = 1),
      (stdData K).OrbitAt (reductive K).smooth n hn (X_lie K) (X_rsq K) := by
  obtain ⟨r⟩ := (stdData K).cascadeParameters_exist (reductive K)
  obtain ⟨E, hE, hsum⟩ := X_neg_cascade K
  obtain ⟨hn, hx, horb⟩ := r.orbit (reductive K) hE
  refine ⟨r.n, hn, ?_⟩
  have htr : ∀ (x : (group K).lie) (hx' : (group K).rsq x = 0), x = X_lie K →
      (stdData K).OrbitAt (reductive K).smooth r.n hn x hx' →
      (stdData K).OrbitAt (reductive K).smooth r.n hn (X_lie K) (X_rsq K) := by
    rintro _ _ rfl h; exact h
  exact htr _ hx hsum horb

end RootDatum

end
end CharTwo.Sp4
