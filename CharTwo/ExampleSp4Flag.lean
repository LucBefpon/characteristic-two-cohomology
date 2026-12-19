import CharTwo.ExampleSp4Torus
import CharTwo.SymbolPairIsomorphism

/-!
# The standard flag `stdFlag` and opposite flag `oppFlag` of `Sp₄`

We prove that `upperSubgroup` (`B_A⁺`) and `lowerSubgroup` (`B_A⁻`, conjugate
via `J`) are Borel subgroups of `Sp₄` over any infinite characteristic-two
field `K`, yielding `stdFlag : (group K).Flag`. Any subgroup strictly
containing `B_A⁺` contains a pair of opposite root subgroups (either `±2ε₁`,
`±2ε₂`, or `±(ε₁ - ε₂)`), hence is non-solvable.

Conjugating `stdFlag` by the involutive symplectic matrix `h₀` sending
`f₁ ↦ v_* = f₁ + f₂` and `f₁ ∧ f₂ ↦ p_* = f₁ ∧ f₂` yields `oppFlag`, whose
opposite Borel stabilizes the flag `k v_* ⊂ ⟨f₁, f₂⟩` and whose opposite
unipotent radical is `J_X`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open AffineGroup CharTwo.Lattice
open scoped commutatorElement

variable (K : Type) [Field K] [CharP K 2]

/-- The symplectic matrix `J` as an element of `Sp₄(K)` in characteristic two. -/
def JMat : Mat K :=
  ⟨J K, by rw [J_transpose_charTwo, J_mul_J_charTwo, Matrix.one_mul]⟩

theorem JMat_inv : (JMat K)⁻¹ = JMat K := by
  apply Mat.ext; intro i j
  rw [Mat.coe_inv_charTwo, JMat, J_transpose_charTwo, J_mul_J_charTwo, Matrix.one_mul]

def JPt : (group K).Point K := (points K K).symm (JMat K)

theorem JPt_inv : (JPt K)⁻¹ = JPt K := by
  apply (points K K).injective
  rw [map_inv, show points K K (JPt K) = JMat K from MulEquiv.apply_symm_apply _ _, JMat_inv]

/-- The involutive symplectic matrix `h₀` sending `(e₁, f₁, e₂, f₂)` to
`(e₁, f₁ + f₂, e₁ + e₂, f₂)`. -/
def h0Mat : Mat K :=
  ⟨!![1, 0, 1, 0;
      0, 1, 0, 0;
      0, 0, 1, 0;
      0, 1, 0, 1], by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K]
    fin_cases i <;> fin_cases j <;> simp [swap, CharTwo.add_self_eq_zero]⟩

theorem h0Mat_sq : h0Mat K * h0Mat K = 1 := by
  apply Mat.ext; intro i j
  rw [Mat.mul_apply, Mat.coe_one, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [h0Mat, CharTwo.add_self_eq_zero]

theorem h0Mat_inv : (h0Mat K)⁻¹ = h0Mat K :=
  inv_eq_of_mul_eq_one_right (h0Mat_sq K)

def h0Pt : (group K).Point K := (points K K).symm (h0Mat K)

theorem h0Pt_inv : (h0Pt K)⁻¹ = h0Pt K := by
  apply (points K K).injective
  rw [map_inv, show points K K (h0Pt K) = h0Mat K from MulEquiv.apply_symm_apply _ _, h0Mat_inv]

/-! ## Root subgroups and non-solvability of opposite root pairs -/

def u2e1 (c : K) : Mat K := upperUniMat K 0 c 0 0
def u2e2 (c : K) : Mat K := upperUniMat K 0 0 c 0
def ue1pe2 (c : K) : Mat K := upperUniMat K 0 0 0 c
def ue1me2 (c : K) : Mat K := upperUniMat K c 0 0 0
def uneg2e1 (c : K) : Mat K := transvec ![0, 1, 0, 0] c
def uneg2e2 (c : K) : Mat K := transvec ![0, 0, 0, 1] c
def uneg_e1me2 (c : K) : Mat K := JMat K * ue1me2 K c * JMat K

theorem u2e1_eq_transvec (c : K) : u2e1 K c = transvec ![1, 0, 0, 0] c := by
  apply Mat.ext; intro i j
  rw [transvec_apply]
  fin_cases i <;> fin_cases j <;> simp [u2e1, upperUniMat, J_mulVec_apply]

theorem u2e2_eq_transvec (c : K) : u2e2 K c = transvec ![0, 0, 1, 0] c := by
  apply Mat.ext; intro i j
  rw [transvec_apply]
  fin_cases i <;> fin_cases j <;> simp [u2e2, upperUniMat, J_mulVec_apply]

theorem u2e1_mem_upper (c : K) : (points K K).symm (u2e1 K c) ∈ upperSubgroup K := by
  intro i j hij; rw [MulEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [u2e1, upperUniMat]

theorem u2e2_mem_upper (c : K) : (points K K).symm (u2e2 K c) ∈ upperSubgroup K := by
  intro i j hij; rw [MulEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [u2e2, upperUniMat]

theorem ue1pe2_mem_upper (c : K) : (points K K).symm (ue1pe2 K c) ∈ upperSubgroup K := by
  intro i j hij; rw [MulEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [ue1pe2, upperUniMat]

theorem ue1me2_mem_upper (c : K) : (points K K).symm (ue1me2 K c) ∈ upperSubgroup K := by
  intro i j hij; rw [MulEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [ue1me2, upperUniMat]

private theorem not_solvable_of_rootPair [Infinite K] {C : Subgroup ((group K).Point K)}
    (Upos Uneg : K → (group K).Point K)
    (hpos : ∀ x, Upos x ∈ C) (hneg : ∀ x, Uneg x ∈ C)
    (hne : Upos 1 ≠ 1)
    (hcommP : ∀ (u : K), u ≠ 0 → ∀ x : K,
      ⁅(Upos u * Uneg u⁻¹ * Upos u) * (Upos 1 * Uneg 1 * Upos 1), Upos x⁆ =
        Upos ((u ^ 2 + 1) * x))
    (hcommN : ∀ (u : K), u ≠ 0 → ∀ x : K,
      ⁅(Upos u⁻¹ * Uneg u * Upos u⁻¹) * (Upos 1 * Uneg 1 * Upos 1), Uneg x⁆ =
        Uneg ((u ^ 2 + 1) * x)) :
    ¬ Group.IsSolvable C := by
  classical
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have hu0 : u ≠ 0 := fun h => hu (by simp [h])
  have hu1 : u ≠ 1 := fun h => hu (by simp [h])
  have hu2 : u ^ 2 + 1 ≠ 0 := by
    intro h
    have hsq : (u + 1) ^ 2 = 0 := by rw [CharTwo.add_sq, one_pow]; exact h
    have h0 := eq_zero_of_pow_eq_zero hsq
    exact hu1 (CharTwo.add_eq_zero.mp h0)
  have step : ∀ n : ℕ,
      (∀ x : K, (⟨Upos x, hpos x⟩ : C) ∈ Subgroup.derivedSeries C n) ∧
      (∀ x : K, (⟨Uneg x, hneg x⟩ : C) ∈ Subgroup.derivedSeries C n) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => trivial, fun _ => trivial⟩
    | succ n ih =>
      let H := Subgroup.derivedSeries C n
      let dP : C :=
        (⟨Upos u, hpos u⟩ * ⟨Uneg u⁻¹, hneg u⁻¹⟩ * ⟨Upos u, hpos u⟩) *
        (⟨Upos 1, hpos 1⟩ * ⟨Uneg 1, hneg 1⟩ * ⟨Upos 1, hpos 1⟩)
      let dN : C :=
        (⟨Upos u⁻¹, hpos u⁻¹⟩ * ⟨Uneg u, hneg u⟩ * ⟨Upos u⁻¹, hpos u⁻¹⟩) *
        (⟨Upos 1, hpos 1⟩ * ⟨Uneg 1, hneg 1⟩ * ⟨Upos 1, hpos 1⟩)
      have hdP : dP ∈ H := H.mul_mem
        (H.mul_mem (H.mul_mem (ih.1 u) (ih.2 u⁻¹)) (ih.1 u))
        (H.mul_mem (H.mul_mem (ih.1 1) (ih.2 1)) (ih.1 1))
      have hdN : dN ∈ H := H.mul_mem
        (H.mul_mem (H.mul_mem (ih.1 u⁻¹) (ih.2 u)) (ih.1 u⁻¹))
        (H.mul_mem (H.mul_mem (ih.1 1) (ih.2 1)) (ih.1 1))
      refine ⟨fun x => ?_, fun x => ?_⟩
      · let y := (u ^ 2 + 1)⁻¹ * x
        have hc : ⁅dP, (⟨Upos y, hpos y⟩ : C)⁆ ∈ Subgroup.derivedSeries C (n + 1) :=
          Subgroup.commutator_mem_commutator hdP (ih.1 y)
        have heq : ⁅dP, (⟨Upos y, hpos y⟩ : C)⁆ = (⟨Upos x, hpos x⟩ : C) := by
          apply Subtype.ext
          change ⁅(Upos u * Uneg u⁻¹ * Upos u) * (Upos 1 * Uneg 1 * Upos 1), Upos y⁆ = Upos x
          rw [hcommP u hu0 y]
          congr 1; simp only [y, ← mul_assoc, mul_inv_cancel₀ hu2, one_mul]
        rwa [heq] at hc
      · let y := (u ^ 2 + 1)⁻¹ * x
        have hc : ⁅dN, (⟨Uneg y, hneg y⟩ : C)⁆ ∈ Subgroup.derivedSeries C (n + 1) :=
          Subgroup.commutator_mem_commutator hdN (ih.2 y)
        have heq : ⁅dN, (⟨Uneg y, hneg y⟩ : C)⁆ = (⟨Uneg x, hneg x⟩ : C) := by
          apply Subtype.ext
          change ⁅(Upos u⁻¹ * Uneg u * Upos u⁻¹) * (Upos 1 * Uneg 1 * Upos 1), Uneg y⁆ = Uneg x
          rw [hcommN u hu0 y]
          congr 1; simp only [y, ← mul_assoc, mul_inv_cancel₀ hu2, one_mul]
        rwa [heq] at hc
  intro hsolv
  obtain ⟨n, hn⟩ := hsolv
  have hmem := (step n).1 1
  rw [hn, Subgroup.mem_bot] at hmem
  exact hne (congrArg Subtype.val hmem)

private theorem transvec_scale (u : Fin 4 → K) (a c : K) :
    transvec (a • u) c = transvec u (a ^ 2 * c) := by
  apply Mat.ext; intro i j
  rw [transvec_apply, transvec_apply]
  fin_cases i <;> fin_cases j <;> simp [J_mulVec_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem not_solvable_2e1 [Infinite K] {C : Subgroup ((group K).Point K)}
    (hBC : upperSubgroup K ≤ C) (hneg : ∀ x : K, (points K K).symm (uneg2e1 K x) ∈ C) :
    ¬ Group.IsSolvable C := by
  let f := (points K K).symm
  have hdiag (u : K) (hu : u ≠ 0) :
      (u2e1 K u * uneg2e1 K u⁻¹ * u2e1 K u) * (u2e1 K 1 * uneg2e1 K 1 * u2e1 K 1) =
        diagMat K ![Units.mk0 u hu, 1] := by
    apply Mat.ext; intro i j
    simp only [Mat.mul_apply, u2e1, upperUniMat, uneg2e1, transvec_apply, J_mulVec_apply,
      diagMat_apply]
    fin_cases i <;> fin_cases j <;> simp [hu, CharTwo.add_self_eq_zero, CharTwo.neg_eq]
  refine not_solvable_of_rootPair K (fun x => f (u2e1 K x)) (fun x => f (uneg2e1 K x))
    (fun x => hBC (u2e1_mem_upper K x)) hneg ?_ ?_ ?_
  · intro h
    have h1 := congrArg (fun g => (points K K g).val 0 1) h
    simp [f, u2e1, upperUniMat] at h1
  · intro u hu x
    apply (points K K).injective
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    simp only [f, map_mul, MulEquiv.apply_symm_apply, hdiag u hu]
    rw [u2e1_eq_transvec, u2e1_eq_transvec, conj_transvec, transvec_inv_charTwo]
    have hvec : (diagMat K ![Units.mk0 u hu, 1]).val.mulVec ![1, 0, 0, 0] = u • ![1, 0, 0, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, diagMat_apply]
    rw [hvec, transvec_scale, transvec_add, add_mul, one_mul]
  · intro u hu x
    apply (points K K).injective
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    have hui : u⁻¹ ≠ 0 := inv_ne_zero hu
    simp only [f, map_mul, MulEquiv.apply_symm_apply]
    have hd := hdiag u⁻¹ hui; rw [inv_inv] at hd; rw [hd]
    rw [uneg2e1, conj_transvec, transvec_inv_charTwo]
    have hvec : (diagMat K ![Units.mk0 u⁻¹ hui, 1]).val.mulVec ![0, 1, 0, 0] =
        u • ![0, 1, 0, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, diagMat_apply]
    rw [hvec, transvec_scale, transvec_add, add_mul, one_mul]; rfl

private theorem not_solvable_2e2 [Infinite K] {C : Subgroup ((group K).Point K)}
    (hBC : upperSubgroup K ≤ C) (hneg : ∀ x : K, (points K K).symm (uneg2e2 K x) ∈ C) :
    ¬ Group.IsSolvable C := by
  let f := (points K K).symm
  have hdiag (u : K) (hu : u ≠ 0) :
      (u2e2 K u * uneg2e2 K u⁻¹ * u2e2 K u) * (u2e2 K 1 * uneg2e2 K 1 * u2e2 K 1) =
        diagMat K ![1, Units.mk0 u hu] := by
    apply Mat.ext; intro i j
    simp only [Mat.mul_apply, u2e2, upperUniMat, uneg2e2, transvec_apply, J_mulVec_apply,
      diagMat_apply]
    fin_cases i <;> fin_cases j <;> simp [hu, CharTwo.add_self_eq_zero, CharTwo.neg_eq]
  refine not_solvable_of_rootPair K (fun x => f (u2e2 K x)) (fun x => f (uneg2e2 K x))
    (fun x => hBC (u2e2_mem_upper K x)) hneg ?_ ?_ ?_
  · intro h
    have h1 := congrArg (fun g => (points K K g).val 2 3) h
    simp [f, u2e2, upperUniMat] at h1
  · intro u hu x
    apply (points K K).injective
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    simp only [f, map_mul, MulEquiv.apply_symm_apply, hdiag u hu]
    rw [u2e2_eq_transvec, u2e2_eq_transvec, conj_transvec, transvec_inv_charTwo]
    have hvec : (diagMat K ![1, Units.mk0 u hu]).val.mulVec ![0, 0, 1, 0] = u • ![0, 0, 1, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, diagMat_apply]
    rw [hvec, transvec_scale, transvec_add, add_mul, one_mul]
  · intro u hu x
    apply (points K K).injective
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    have hui : u⁻¹ ≠ 0 := inv_ne_zero hu
    simp only [f, map_mul, MulEquiv.apply_symm_apply]
    have hd := hdiag u⁻¹ hui; rw [inv_inv] at hd; rw [hd]
    rw [uneg2e2, conj_transvec, transvec_inv_charTwo]
    have hvec : (diagMat K ![1, Units.mk0 u⁻¹ hui]).val.mulVec ![0, 0, 0, 1] =
        u • ![0, 0, 0, 1] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, diagMat_apply]
    rw [hvec, transvec_scale, transvec_add, add_mul, one_mul]; rfl

private theorem uneg_e1me2_val (x : K) (i j : Fin 4) : (uneg_e1me2 K x).val i j =
    (!![1, 0, 0, 0; 0, 1, 0, x; x, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) K) i j := by
  simp only [uneg_e1me2, Mat.mul_apply, JMat, ue1me2, upperUniMat]
  fin_cases i <;> fin_cases j <;> simp [J, CharTwo.neg_eq]

private theorem ue1me2_val (x : K) (i j : Fin 4) : (ue1me2 K x).val i j =
    (!![1, 0, x, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, x, 0, 1] : Matrix (Fin 4) (Fin 4) K) i j := by
  simp only [ue1me2, upperUniMat]
  fin_cases i <;> fin_cases j <;> simp

private theorem diagMat_inv_pair (a b : Kˣ) : (diagMat K ![a, b])⁻¹ = diagMat K ![a⁻¹, b⁻¹] := by
  apply inv_eq_of_mul_eq_one_right; apply Mat.ext; intro i j
  rw [Mat.mul_apply]; fin_cases i <;> fin_cases j <;> simp [diagMat_apply]

private theorem e1me2_hdiag (u : K) (hu : u ≠ 0) :
    (ue1me2 K u * uneg_e1me2 K u⁻¹ * ue1me2 K u) * (ue1me2 K 1 * uneg_e1me2 K 1 * ue1me2 K 1) =
      diagMat K ![Units.mk0 u hu, (Units.mk0 u hu)⁻¹] := by
  apply Mat.ext; intro i j
  simp only [Mat.mul_apply, ue1me2_val, uneg_e1me2_val, diagMat_apply]
  fin_cases i <;> fin_cases j <;> simp [hu, CharTwo.add_self_eq_zero]

private theorem e1me2_conj_u (a b : Kˣ) (x : K) :
    diagMat K ![a, b] * ue1me2 K x * (diagMat K ![a, b])⁻¹ =
      ue1me2 K ((a : K) * (b : K)⁻¹ * x) := by
  rw [diagMat_inv_pair]; apply Mat.ext; intro i j
  simp only [Mat.mul_apply, diagMat_apply, ue1me2_val]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem e1me2_conj_n (a b : Kˣ) (x : K) :
    diagMat K ![a, b] * uneg_e1me2 K x * (diagMat K ![a, b])⁻¹ =
      uneg_e1me2 K ((a : K)⁻¹ * (b : K) * x) := by
  rw [diagMat_inv_pair]; apply Mat.ext; intro i j
  simp only [Mat.mul_apply, diagMat_apply, uneg_e1me2_val]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem not_solvable_e1me2 [Infinite K] {C : Subgroup ((group K).Point K)}
    (hBC : upperSubgroup K ≤ C) (hneg : ∀ x : K, (points K K).symm (uneg_e1me2 K x) ∈ C) :
    ¬ Group.IsSolvable C := by
  let f := (points K K).symm
  have hinv_u (x : K) : (ue1me2 K x)⁻¹ = ue1me2 K x := by
    apply inv_eq_of_mul_eq_one_right; apply Mat.ext; intro i j
    simp only [Mat.mul_apply, ue1me2_val, Mat.coe_one, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [CharTwo.add_self_eq_zero]
  have hinv_n (x : K) : (uneg_e1me2 K x)⁻¹ = uneg_e1me2 K x := by
    apply inv_eq_of_mul_eq_one_right; apply Mat.ext; intro i j
    simp only [Mat.mul_apply, uneg_e1me2_val, Mat.coe_one, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [CharTwo.add_self_eq_zero]
  have hmul_u (x y : K) : ue1me2 K x * ue1me2 K y = ue1me2 K (x + y) := by
    apply Mat.ext; intro i j; simp only [Mat.mul_apply, ue1me2_val]
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  have hmul_n (x y : K) : uneg_e1me2 K x * uneg_e1me2 K y = uneg_e1me2 K (x + y) := by
    apply Mat.ext; intro i j; simp only [Mat.mul_apply, uneg_e1me2_val]
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  refine not_solvable_of_rootPair K (fun x => f (ue1me2 K x)) (fun x => f (uneg_e1me2 K x))
    (fun x => hBC (ue1me2_mem_upper K x)) hneg ?_ ?_ ?_
  · intro h
    have h1 := congrArg (fun g => (points K K g).val 0 2) h
    simp [f, ue1me2_val] at h1
  · intro u hu x
    apply (points K K).injective
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    simp only [f, map_mul, MulEquiv.apply_symm_apply, e1me2_hdiag K u hu, hinv_u]
    rw [e1me2_conj_u, hmul_u]
    congr 1; simp [pow_two]; ring
  · intro u hu x
    apply (points K K).injective
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    have hui : u⁻¹ ≠ 0 := inv_ne_zero hu
    simp only [f, map_mul, MulEquiv.apply_symm_apply, hinv_n]
    have hd := e1me2_hdiag K u⁻¹ hui; rw [inv_inv] at hd; rw [hd]
    rw [e1me2_conj_n, hmul_n]
    congr 1; simp [pow_two]; ring

private theorem conj_perm_ue1me2 (M3 : Mat K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hM3_eq : M3.val = !![0, 0, b, 0; 0, 0, 0, b⁻¹; a, 0, 0, 0; 0, a⁻¹, 0, 0]) (x : K) :
    M3 * ue1me2 K (b * a⁻¹ * x) * M3⁻¹ = uneg_e1me2 K x := by
  have hM3inv : (M3⁻¹).val = !![0, 0, a⁻¹, 0; 0, 0, 0, a; b⁻¹, 0, 0, 0; 0, b, 0, 0] := by
    rw [Mat.coe_inv_charTwo, hM3_eq]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K]
    fin_cases i <;> fin_cases j <;> simp [swap]
  apply Mat.ext; intro i j
  simp only [Mat.mul_apply, hM3_eq, hM3inv, ue1me2_val, uneg_e1me2_val]
  fin_cases i <;> fin_cases j <;> simp [ha, hb] <;> field_simp [ha, hb]

private theorem upper_borel_case3 [Infinite K] {C : Subgroup ((group K).Point K)}
    (hc : Group.IsSolvable C) (hBC : upperSubgroup K ≤ C)
    {M : Mat K} (hM : (points K K).symm M ∈ C)
    (h10 : M.val 1 0 = 0) (h30 : M.val 3 0 = 0) (h20 : M.val 2 0 ≠ 0) : False := by
  have hL {u : Mat K} (hu : (points K K).symm u ∈ upperSubgroup K)
      {m : Mat K} (hm : (points K K).symm m ∈ C) :
      (points K K).symm (u * m) ∈ C := by
    rw [map_mul]; exact C.mul_mem (hBC hu) hm
  have hR {u : Mat K} (hu : (points K K).symm u ∈ upperSubgroup K)
      {m : Mat K} (hm : (points K K).symm m ∈ C) :
      (points K K).symm (m * u) ∈ C := by
    rw [map_mul]; exact C.mul_mem hm (hBC hu)
  have hTe2 : ∀ c : K, (points K K).symm (transvec ![0, 0, 1, 0] c) ∈ C := fun c => by
    rw [← u2e2_eq_transvec]; exact hBC (u2e2_mem_upper K c)
  let M1 := ue1me2 K (M.val 0 0 / M.val 2 0) * M
  have hM1 : (points K K).symm M1 ∈ C := hL (ue1me2_mem_upper K _) hM
  have hc0 : M1.val 0 0 = 0 ∧ M1.val 1 0 = 0 ∧ M1.val 2 0 = M.val 2 0 ∧ M1.val 3 0 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [M1, Mat.mul_apply, ue1me2_val, div_mul_cancel₀ _ h20, CharTwo.add_self_eq_zero]
    · simp [M1, Mat.mul_apply, ue1me2_val, h10]
    · simp [M1, Mat.mul_apply, ue1me2_val]
    · simp [M1, Mat.mul_apply, ue1me2_val, h10, h30]
  have h32 : M1.val 3 2 = 0 := by
    have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) K => X 0 2) M1.prop
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
      hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2, swap] at h
    simp only [ite_true, ite_false, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add,
      mul_one] at h
    exact (mul_eq_zero.mp h).resolve_left h20
  by_cases h12 : M1.val 1 2 ≠ 0
  · let M2 := u2e1 K (M1.val 0 2 / M1.val 1 2) * (ue1pe2 K (M1.val 2 2 / M1.val 1 2) * M1)
    have hM2 : (points K K).symm M2 ∈ C :=
      hL (u2e1_mem_upper K _) (hL (ue1pe2_mem_upper K _) hM1)
    have hcol : M2.val.mulVec ![0, 0, 1, 0] = M1.val 1 2 • ![0, 1, 0, 0] := by
      ext i
      simp only [M2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Mat.mul_apply, u2e1,
        ue1pe2, upperUniMat, Pi.smul_apply, smul_eq_mul]
      fin_cases i
      · simp [h32, div_mul_cancel₀ _ h12, CharTwo.add_self_eq_zero]
      · simp
      · simp [div_mul_cancel₀ _ h12, CharTwo.add_self_eq_zero]
      · simp [h32]
    refine not_solvable_2e1 K hBC (fun x => ?_) hc
    have hmem : (points K K).symm (transvec (M2.val.mulVec ![0, 0, 1, 0]) ((M1.val 1 2 ^ 2)⁻¹ * x)) ∈ C := by
      rw [← conj_transvec, map_mul, map_mul, map_inv]
      exact C.mul_mem (C.mul_mem hM2 (hTe2 _)) (C.inv_mem hM2)
    rw [hcol, transvec_scale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h12), one_mul] at hmem
    exact hmem
  · push Not at h12
    have hy0 : M1.val 0 2 ≠ 0 := by
      intro h02
      have hcol2 : M1.val.mulVec ![M1.val 2 2, 0, M.val 2 0, 0] = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply]
        fin_cases i
        · simp [hc0.1, h02]
        · simp [hc0.2.1, h12]
        · simp [hc0.2.2.1]; rw [mul_comm (M1.val 2 2), CharTwo.add_self_eq_zero]
        · simp [hc0.2.2.2, h32]
      have h0 := congrArg (M1⁻¹).val.mulVec hcol2
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Mat.coe_mul, inv_mul_cancel,
        Mat.coe_one, Matrix.one_mulVec] at h0
      exact h20 (congrFun h0 2)
    let M2 := M1 * ue1me2 K (M1.val 2 2 / M.val 2 0)
    have hM2 : (points K K).symm M2 ∈ C := hR (ue1me2_mem_upper K _) hM1
    have he2 : M2.val 0 0 = 0 ∧ M2.val 1 0 = 0 ∧ M2.val 2 0 = M.val 2 0 ∧ M2.val 3 0 = 0 ∧
        M2.val 0 2 = M1.val 0 2 ∧ M2.val 1 2 = 0 ∧ M2.val 2 2 = 0 ∧ M2.val 3 2 = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [M2, Mat.mul_apply, ue1me2_val, hc0.1]
      · simp [M2, Mat.mul_apply, ue1me2_val, hc0.2.1]
      · simp [M2, Mat.mul_apply, ue1me2_val, hc0.2.2.1]
      · simp [M2, Mat.mul_apply, ue1me2_val, hc0.2.2.2]
      · simp [M2, Mat.mul_apply, ue1me2_val, hc0.1]
      · simp [M2, Mat.mul_apply, ue1me2_val, hc0.2.1, h12]
      · simp [M2, Mat.mul_apply, ue1me2_val, hc0.2.2.1]
        rw [mul_div_cancel₀ _ h20, CharTwo.add_self_eq_zero]
      · simp [M2, Mat.mul_apply, ue1me2_val, hc0.2.2.2, h32]
    have hf1 : M2.val 3 1 = (M.val 2 0)⁻¹ ∧ M2.val 1 1 = 0 ∧
        M2.val 1 3 = (M1.val 0 2)⁻¹ ∧ M2.val 3 3 = 0 := by
      have p01 := congrArg (fun X : Matrix (Fin 4) (Fin 4) K => X 0 1) M2.prop
      have p21 := congrArg (fun X : Matrix (Fin 4) (Fin 4) K => X 2 1) M2.prop
      have p03 := congrArg (fun X : Matrix (Fin 4) (Fin 4) K => X 0 3) M2.prop
      have p23 := congrArg (fun X : Matrix (Fin 4) (Fin 4) K => X 2 3) M2.prop
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
        he2.1, he2.2.1, he2.2.2.1, he2.2.2.2.1, he2.2.2.2.2.1, he2.2.2.2.2.2.1,
        he2.2.2.2.2.2.2.1, he2.2.2.2.2.2.2.2, swap] at p01 p21 p03 p23
      simp only [ite_true, ite_false, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add,
        mul_one] at p01 p21 p03 p23
      refine ⟨inv_eq_of_mul_eq_one_right p01 |>.symm, (mul_eq_zero.mp p21).resolve_left hy0,
        inv_eq_of_mul_eq_one_right p23 |>.symm, (mul_eq_zero.mp p03).resolve_left h20⟩
    let M3 := u2e1 K (M2.val 0 3 / M2.val 1 3) *
      (u2e2 K (M2.val 2 1 / M2.val 3 1) * (ue1pe2 K (M2.val 0 1 / M2.val 3 1) * M2))
    have hM3 : (points K K).symm M3 ∈ C :=
      hL (u2e1_mem_upper K _) (hL (u2e2_mem_upper K _) (hL (ue1pe2_mem_upper K _) hM2))
    have h31ne : M2.val 3 1 ≠ 0 := by rw [hf1.1]; exact inv_ne_zero h20
    have h13ne : M2.val 1 3 ≠ 0 := by rw [hf1.2.2.1]; exact inv_ne_zero hy0
    have hM3_23 : M3.val 2 3 = 0 := by
      have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) K => X 1 3) M3.prop
      have h01 : M3.val 0 1 = 0 := by
        simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, hf1.2.1,
          div_mul_cancel₀ _ h31ne, CharTwo.add_self_eq_zero]
      have h21 : M3.val 2 1 = 0 := by
        simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, hf1.2.1,
          div_mul_cancel₀ _ h31ne, CharTwo.add_self_eq_zero]
      have h11 : M3.val 1 1 = 0 := by
        simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, hf1.2.1]
      have h31 : M3.val 3 1 = (M.val 2 0)⁻¹ := by
        simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, hf1.1]
      have h33 : M3.val 3 3 = 0 := by
        simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, hf1.2.2.2]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
        h01, h11, h21, h31, h33, swap] at h
      simp only [ite_true, ite_false, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add,
        mul_one] at h
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero h20)
    have hM3_eq : M3.val = !![0, 0, M1.val 0 2, 0;
                              0, 0, 0, (M1.val 0 2)⁻¹;
                              M.val 2 0, 0, 0, 0;
                              0, (M.val 2 0)⁻¹, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, he2.1, he2.2.1, he2.2.2.2.1]
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, hf1.2.1,
          div_mul_cancel₀ _ h31ne, CharTwo.add_self_eq_zero]
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, he2.2.2.2.2.1,
          he2.2.2.2.2.2.1, he2.2.2.2.2.2.2.2]
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, hf1.2.2.2,
          div_mul_cancel₀ _ h13ne, CharTwo.add_self_eq_zero]
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, he2.2.1]
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, hf1.2.1]
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, he2.2.2.2.2.2.1]
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, hf1.2.2.1]
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, he2.2.1, he2.2.2.1,
          he2.2.2.2.1]
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, hf1.2.1,
          div_mul_cancel₀ _ h31ne, CharTwo.add_self_eq_zero]
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, he2.2.2.2.2.2.1,
          he2.2.2.2.2.2.2.1, he2.2.2.2.2.2.2.2]
      · exact hM3_23
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, he2.2.2.2.1]
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, hf1.1]
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, he2.2.2.2.2.2.2.2]
      · simp [M3, Mat.mul_apply, u2e1, u2e2, ue1pe2, upperUniMat, hf1.2.2.2]
    refine not_solvable_e1me2 K hBC (fun x => ?_) hc
    rw [← conj_perm_ue1me2 K M3 h20 hy0 hM3_eq x, map_mul, map_mul, map_inv]
    exact C.mul_mem (C.mul_mem hM3 (hBC (ue1me2_mem_upper K _))) (C.inv_mem hM3)

/-- Maximality of `upperSubgroup`: every strictly larger subgroup is non-solvable. -/
theorem upper_borel [Infinite K] : (group K).Borel (upperSubgroup K) := by
  refine ⟨⟨upper_closed K, upper_connected K, upper_solvable K⟩, fun C hc hBC => ?_⟩
  apply le_antisymm _ hBC
  intro g hg
  by_contra hnot
  exfalso
  let M := points K K g
  have hM : (points K K).symm M ∈ C := by rwa [MulEquiv.symm_apply_apply]
  have hL {u : Mat K} (hu : (points K K).symm u ∈ upperSubgroup K)
      {m : Mat K} (hm : (points K K).symm m ∈ C) :
      (points K K).symm (u * m) ∈ C := by
    rw [map_mul]; exact C.mul_mem (hBC hu) hm
  have conj_transvec_mem {m : Mat K} (hm : (points K K).symm m ∈ C)
      {v : Fin 4 → K} (hv : ∀ c : K, (points K K).symm (transvec v c) ∈ C) (c : K) :
      (points K K).symm (transvec (m.val.mulVec v) c) ∈ C := by
    rw [← conj_transvec, map_mul, map_mul, map_inv]
    exact C.mul_mem (C.mul_mem hm (hv c)) (C.inv_mem hm)
  have hTe1 : ∀ c : K, (points K K).symm (transvec ![1, 0, 0, 0] c) ∈ C := fun c => by
    rw [← u2e1_eq_transvec]; exact hBC (u2e1_mem_upper K c)
  have hTe2 : ∀ c : K, (points K K).symm (transvec ![0, 0, 1, 0] c) ∈ C := fun c => by
    rw [← u2e2_eq_transvec]; exact hBC (u2e2_mem_upper K c)
  -- Case 1: M 1 0 ≠ 0 -> conjugate T(e₁) into T(f₁)
  by_cases h10 : M.val 1 0 ≠ 0
  · let M1 := u2e1 K ((M.val 0 0 + M.val 3 0 / M.val 1 0 * M.val 2 0) / M.val 1 0) *
      (ue1pe2 K (M.val 2 0 / M.val 1 0) * (ue1me2 K (M.val 3 0 / M.val 1 0) * M))
    have hM1 : (points K K).symm M1 ∈ C :=
      hL (u2e1_mem_upper K _) (hL (ue1pe2_mem_upper K _) (hL (ue1me2_mem_upper K _) hM))
    have hcol : M1.val.mulVec ![1, 0, 0, 0] = M.val 1 0 • ![0, 1, 0, 0] := by
      ext i
      simp only [M1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Mat.mul_apply, u2e1, ue1pe2,
        ue1me2, upperUniMat, Pi.smul_apply, smul_eq_mul]
      fin_cases i
      · simp [div_mul_cancel₀ _ h10, CharTwo.add_self_eq_zero]
      · simp
      · simp [div_mul_cancel₀ _ h10, CharTwo.add_self_eq_zero]
      · simp [div_mul_cancel₀ _ h10, CharTwo.add_self_eq_zero]
    refine not_solvable_2e1 K hBC (fun x => ?_) hc.2.2
    have hmem := conj_transvec_mem hM1 hTe1 ((M.val 1 0 ^ 2)⁻¹ * x)
    rw [hcol, transvec_scale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h10), one_mul] at hmem
    exact hmem
  · push Not at h10
    -- Case 2: M 3 0 ≠ 0 -> conjugate T(e₁) into T(f₂)
    by_cases h30 : M.val 3 0 ≠ 0
    · let M1 := ue1pe2 K (M.val 0 0 / M.val 3 0) * (u2e2 K (M.val 2 0 / M.val 3 0) * M)
      have hM1 : (points K K).symm M1 ∈ C :=
        hL (ue1pe2_mem_upper K _) (hL (u2e2_mem_upper K _) hM)
      have hcol : M1.val.mulVec ![1, 0, 0, 0] = M.val 3 0 • ![0, 0, 0, 1] := by
        ext i
        simp only [M1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Mat.mul_apply, ue1pe2,
          u2e2, upperUniMat, Pi.smul_apply, smul_eq_mul]
        fin_cases i
        · simp [div_mul_cancel₀ _ h30, CharTwo.add_self_eq_zero]
        · simp [h10]
        · simp [h10, div_mul_cancel₀ _ h30, CharTwo.add_self_eq_zero]
        · simp
      refine not_solvable_2e2 K hBC (fun x => ?_) hc.2.2
      have hmem := conj_transvec_mem hM1 hTe1 ((M.val 3 0 ^ 2)⁻¹ * x)
      rw [hcol, transvec_scale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h30), one_mul] at hmem
      exact hmem
    · push Not at h30
      -- Case 3: M 2 0 ≠ 0
      by_cases h20 : M.val 2 0 ≠ 0
      · exact upper_borel_case3 K hc.2.2 hBC hM h10 h30 h20
      · push Not at h20
        -- Case 4: M 1 0 = M 2 0 = M 3 0 = 0, so M 0 0 ≠ 0, hence M 1 2 = M 1 3 = 0, forcing M 3 2 ≠ 0!
        have h00 : M.val 0 0 ≠ 0 := by
          intro h0
          have hcol0 : M.val.mulVec ![1, 0, 0, 0] = 0 := by
            ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h10, h20, h30]
          have h1 := congrArg (M⁻¹).val.mulVec hcol0
          rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Mat.coe_mul, inv_mul_cancel,
            Mat.coe_one, Matrix.one_mulVec] at h1
          exact one_ne_zero (congrFun h1 0)
        have h12 : M.val 1 2 = 0 := by
          have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) K => X 0 2) M.prop
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
            h10, h20, h30, swap] at h
          simp only [ite_true, ite_false, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add,
            mul_one] at h
          exact (mul_eq_zero.mp h).resolve_left h00
        have h13 : M.val 1 3 = 0 := by
          have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) K => X 0 3) M.prop
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
            h10, h20, h30, swap] at h
          simp only [ite_true, ite_false, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add,
            mul_one] at h
          exact (mul_eq_zero.mp h).resolve_left h00
        have h32 : M.val 3 2 ≠ 0 := by
          intro h32'
          apply hnot
          intro i j hij
          fin_cases i <;> fin_cases j <;>
            first | exact absurd hij (by decide) | exact h10 | exact h20 | exact h30 |
                    exact h12 | exact h13 | exact h32'
        let M1 := ue1pe2 K (M.val 0 2 / M.val 3 2) * (u2e2 K (M.val 2 2 / M.val 3 2) * M)
        have hM1 : (points K K).symm M1 ∈ C :=
          hL (ue1pe2_mem_upper K _) (hL (u2e2_mem_upper K _) hM)
        have hcol : M1.val.mulVec ![0, 0, 1, 0] = M.val 3 2 • ![0, 0, 0, 1] := by
          ext i
          simp only [M1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Mat.mul_apply, ue1pe2,
            u2e2, upperUniMat, Pi.smul_apply, smul_eq_mul]
          fin_cases i
          · simp [div_mul_cancel₀ _ h32, CharTwo.add_self_eq_zero]
          · simp [h12]
          · simp [h12, div_mul_cancel₀ _ h32, CharTwo.add_self_eq_zero]
          · simp
        refine not_solvable_2e2 K hBC (fun x => ?_) hc.2.2
        have hmem := conj_transvec_mem hM1 hTe2 ((M.val 3 2 ^ 2)⁻¹ * x)
        rw [hcol, transvec_scale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h32), one_mul] at hmem
        exact hmem

theorem lower_eq_comap :
    lowerSubgroup K = (upperSubgroup K).comap (conjugate (JPt K)).point := by
  ext g
  rw [Subgroup.mem_comap]
  have hconj (i j : Fin 4) :
      (points K K ((conjugate (JPt K)).point g)).val i j =
        (points K K g).val (swap i) (swap j) := by
    rw [conjugate_point, map_mul, map_mul, map_inv]
    have hb : points K K (base K (JPt K)) = JMat K := MulEquiv.apply_symm_apply _ _
    rw [hb, JMat_inv]
    change (J K * (points K K g).val * J K) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (swap j)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (swap i)]
      · rw [J_apply_alg K, J_apply_alg K, swap_swap, ite_eq_left rfl, ite_eq_left rfl, one_mul,
          mul_one]
      · intro k _ hk
        rw [J_apply_alg K, ite_eq_right hk, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      rw [J_apply_alg K]
      have hne : j ≠ swap k := fun h => hk (by rw [h, swap_swap])
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · intro hg i j hij
    rw [hconj]
    exact hg (swap i) (swap j) (ord_swap_lt.mpr hij)
  · intro hg i j hij
    have h := hg (swap i) (swap j) (ord_swap_lt.mpr hij)
    rw [hconj, swap_swap, swap_swap] at h
    exact h

theorem lower_borel [Infinite K] : (group K).Borel (lowerSubgroup K) := by
  rw [lower_eq_comap]
  exact (upper_borel K).transport (JPt K)

/-- The standard flag `F_A` of `Sp₄`: diagonal torus `stdTorus`, Borel `B_A⁺`, opposite `B_A⁻`. -/
abbrev stdFlag [Infinite K] : (group K).Flag where
  rank := 2
  T := stdTorus K
  maximal := stdTorus_maximal K
  plus := upperSubgroup K
  minus := lowerSubgroup K
  positive := upper_borel K
  negative := lower_borel K
  opposite := upper_inf_lower K

/-- Inner automorphism of `Sp₄` by `h₀`. -/
abbrev h0Iso : (group K).Isomorphism (group K) :=
  AffineGroup.Isomorphism.inner (h0Pt K)

/-- The conjugated flag `F_B = h₀ F_A h₀⁻¹`, placing `k v_* ⊂ ⟨f₁, f₂⟩` in standard
opposite position (so `(oppFlag K).minus` stabilizes `k v_* ⊂ L` and `(oppFlag K).Uminus = J_X`). -/
abbrev oppFlag [Infinite K] : (group K).Flag :=
  (h0Iso K).moveFlag (stdFlag K)

end
end CharTwo.Sp4
