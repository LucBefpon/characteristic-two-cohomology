import CharTwo.ExampleSL3Flag
import CharTwo.DegreeTheorem
import CharTwo.SymbolParityCorollary

/-!
# Root datum A₂, cascade, defect f = 0, and vanishing of odd cohomology for SL₃

For the standard flag `stdFlag` of `SL₃` over an algebraically closed field of
characteristic two:
- The positive roots are `Φ⁺ = {α₁, α₂, α₁ + α₂}` (`N = 3`).
- The longest element `w₀` swaps `α₁ ↔ -α₂` and `ω₁ ↔ -ω₂`.
- The cascade is the singleton `{α₁ + α₂}`, giving `r = 1`, `D = 4`, `t₀ = 1`,
  and **defect `f = 0`**.
- The dominant self-dual monoid `Λ` is `{a • (ω₁ + ω₂) | a ∈ ℕ}`, with
  cohomological degree `2a` and height `4a`.
- Every self-dual weight has even height, so odd cohomology vanishes:
  `Hq (2a + 1) = ⊥` and `FirstExtq (2a + 1) = ⊥`.
-/
namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice Polynomial

def α₁ : Lattice 2 := ![1, -1]
def α₂ : Lattice 2 := ![1, 2]
def α₁₂ : Lattice 2 := ![2, 1]
def ω₁ : Lattice 2 := ![1, 0]
def ω₂ : Lattice 2 := ![1, 1]

theorem α₁_add_α₂ : α₁ + α₂ = α₁₂ := by
  funext i; fin_cases i <;> decide

theorem ω₁_add_ω₂ : ω₁ + ω₂ = α₁₂ := by
  funext i; fin_cases i <;> decide

def corootMap : Lattice 2 → Lattice 2 :=
  fun a => if a = α₁ then ![1, -1] else if a = α₂ then ![0, 1] else ![1, 0]

def w0Equiv : Lattice 2 ≃ₗ[ℤ] Lattice 2 where
  toFun x := ![-x 0, x 1 - x 0]
  map_add' x y := by funext i; fin_cases i <;> simp <;> omega
  map_smul' c x := by
    funext i; fin_cases i
    · simp
    · simp; ring
  invFun x := ![-x 0, x 1 - x 0]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

theorem w0Equiv_α₁ : w0Equiv α₁ = -α₂ := by funext i; fin_cases i <;> decide
theorem w0Equiv_α₂ : w0Equiv α₂ = -α₁ := by funext i; fin_cases i <;> decide
theorem w0Equiv_α₁₂ : w0Equiv α₁₂ = -α₁₂ := by funext i; fin_cases i <;> decide
theorem w0Equiv_ω₁ : w0Equiv ω₁ = -ω₂ := by funext i; fin_cases i <;> decide
theorem w0Equiv_ω₂ : w0Equiv ω₂ = -ω₁ := by funext i; fin_cases i <;> decide

def coord0 (x : Lattice 2) : ℤ := x 0
def coord1 (x : Lattice 2) : ℤ := x 1

variable (K : Type) [Field K] [CharP K 2]

def rootLie {i j : Fin 3} (hij : i ≠ j) : (group K).lie :=
  (lieEquiv K).symm ⟨Matrix.single i j 1, by
    rw [mem_sl3, Matrix.trace, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp⟩

theorem lieEquiv_rootLie {i j : Fin 3} (hij : i ≠ j) :
    (lieEquiv K (rootLie K hij)).val = Matrix.single i j 1 :=
  congrArg Subtype.val ((lieEquiv K).apply_symm_apply _)

theorem rootLie_ne_zero {i j : Fin 3} (hij : i ≠ j) : rootLie K hij ≠ 0 := by
  intro h
  have h1 := congrArg (fun v => (lieEquiv K v).val i j) h
  rw [lieEquiv_rootLie, map_zero] at h1
  simp at h1

theorem rootLie_conj_torus {i j : Fin 3} (hij : i ≠ j) (t : TorusPoints K 2) :
    (conjugate ((stdTorus K).τ t)⁻¹).tangent (rootLie K hij) =
      (diagMat K t i i * diagMat K t⁻¹ j j) • rootLie K hij := by
  apply (lieEquiv K).injective
  apply Subtype.ext
  rw [lie_conj_inv, map_smul, Submodule.coe_smul, lieEquiv_rootLie]
  ext a b
  have ht1 : points K K ((stdTorus K).τ t) = diagMat K t :=
    Matrix.SpecialLinearGroup.ext _ _ (stdTorus_apply K t)
  have ht2 : points K K ((stdTorus K).τ t)⁻¹ = diagMat K t⁻¹ := by
    rw [← map_inv]; exact Matrix.SpecialLinearGroup.ext _ _ (stdTorus_apply K t⁻¹)
  rw [ht1, ht2]
  change ∑ r : Fin 3, (∑ k : Fin 3, diagMat K t a k * Matrix.single i j (1 : K) k r) *
      diagMat K t⁻¹ r b = (diagMat K t i i * diagMat K t⁻¹ j j) • Matrix.single i j (1 : K) a b
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp only [Matrix.single_apply, smul_eq_mul]
      by_cases h : i = a ∧ j = b
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [h]
    · intro k _ hka
      rw [diagMat_apply, ite_eq_right (Ne.symm hka), zero_mul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro r _ hrb
    rw [diagMat_apply, ite_eq_right hrb, mul_zero]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private theorem rootLie_mem_subgroupLie [Infinite K] {i j : Fin 3} (hlt : i < j) :
    rootLie K (ne_of_lt hlt) ∈ subgroupLie (upperSubgroup K) := by
  intro a ha
  let γ : (group K).Point K[X] := (points K K[X]).symm (transvec (ne_of_lt hlt) X)
  have hγ_zero : γ.eval a = 0 := by
    apply Polynomial.funext
    intro s
    rw [eval_zero, ← atScalar_apply K s]
    change (Point.extend (atScalar K s) γ).eval a = 0
    have heq : Point.extend (atScalar K s) γ = transvecPt K (ne_of_lt hlt) s := by
      apply (points K K).injective
      apply Matrix.SpecialLinearGroup.ext
      intro u v
      change (atScalar K s) (γ.eval (entry K u v)) = points K K (transvecPt K (ne_of_lt hlt) s) u v
      rw [points_transvecPt, points_symm_eval, transvec_apply, transvec_apply]
      split_ifs <;> simp [atScalar_apply]
    rw [heq]
    exact ha _ (upper_transvec K hlt s)
  let q : K[X] →ₐ[K] Symbol.Jets.Trunc K 2 := Polynomial.aeval (DualTest.epsilon K)
  have htr : (Matrix.single i j (1 : K)).trace = 0 := by
    rw [Matrix.trace, Fin.sum_univ_three]
    have hij := ne_of_lt hlt
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp
  have hdual : Point.extend q γ = dualPoint K (Matrix.single i j (1 : K)) htr := by
    apply Point.ext
    apply hom_ext
    intro u v
    change q (γ.eval (entry K u v)) = evaluate K (dual (Matrix.single i j 1) htr) (entry K u v)
    rw [points_symm_eval, eval_entry, transvec_apply]
    change q ((if u = v then 1 else 0) + if i = u ∧ j = v then X else 0) =
      DualTest.identityPlus (Matrix.single i j (1 : K)) u v
    rw [DualTest.identityPlus]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.single_apply, smul_eq_mul, map_add, q]
    split_ifs <;> simp
  have heval0 : (dualPoint K (Matrix.single i j (1 : K)) htr).eval a = 0 := by
    rw [← hdual]
    change q (γ.eval a) = 0
    rw [hγ_zero, map_zero]
  have hslope := congrArg (DualTest.slope K K) heval0
  rw [map_zero] at hslope
  have hvec : (rootLie K (ne_of_lt hlt)).val.lin a =
      (group K).vector (atMatrix K (Matrix.single i j 1) htr) a := by
    have heq : (group K).model.atVector (rootLie K (ne_of_lt hlt)) =
        atMatrix K (Matrix.single i j 1) htr := by
      apply jet_ext K
      intro u v _
      rw [at_jet, atMatrix_entry]
      exact congrFun (congrFun (lieEquiv_rootLie K (ne_of_lt hlt)) u) v
    rw [← at_jet, heq, vector_apply]
  have hder := DualTest.slope_derives (dualPoint K (Matrix.single i j 1) htr)
  rw [dual_origin] at hder
  rw [hvec, atMatrix, (group K).vector_ofVector hder]
  exact hslope

theorem positive_root_iff [Infinite K] (a : Lattice 2) :
    (stdFlag K).PositiveRoot a ↔ a ∈ ({α₁, α₂, α₁₂} : Finset (Lattice 2)) := by
  have hchar (t : TorusPoints K 2) :
      diagMat K t 0 0 * diagMat K t⁻¹ 1 1 = (character α₁ t : K) ∧
      diagMat K t 1 1 * diagMat K t⁻¹ 2 2 = (character α₂ t : K) ∧
      diagMat K t 0 0 * diagMat K t⁻¹ 2 2 = (character α₁₂ t : K) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [diagMat_apply, ite_true, character, Fin.prod_univ_two, α₁, Units.val_mul]
      simp [zpow_neg, Pi.inv_apply]
    · simp only [diagMat_apply, ite_true, character, Fin.prod_univ_two, α₂, Units.val_mul]
      simp [Pi.inv_apply, pow_two]; ring
    · simp only [diagMat_apply, ite_true, character, Fin.prod_univ_two, α₁₂, Units.val_mul]
      simp [Pi.inv_apply, pow_two]; ring
  constructor
  · rintro ⟨ha0, v, hvB, hv0, hconj⟩
    let M := (lieEquiv K v).val
    have hlow : M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 :=
      ⟨hvB (entry K 1 0) (fun b hb => hb.1),
       hvB (entry K 2 0) (fun b hb => hb.2.1),
       hvB (entry K 2 1) (fun b hb => hb.2.2)⟩
    have hact (t : TorusPoints K 2) (i j : Fin 3) :
        diagMat K t i i * M i j * diagMat K t⁻¹ j j = (character a t : K) * M i j := by
      have hc := congrArg (fun w => (lieEquiv K w).val i j) (hconj t)
      rw [lie_conj_inv, map_smul] at hc
      have ht1 : points K K ((stdTorus K).τ t) = diagMat K t :=
        Matrix.SpecialLinearGroup.ext _ _ (stdTorus_apply K t)
      have ht2 : points K K ((stdTorus K).τ t)⁻¹ = diagMat K t⁻¹ := by
        rw [← map_inv]; exact Matrix.SpecialLinearGroup.ext _ _ (stdTorus_apply K t⁻¹)
      change (points K K ((stdTorus K).τ t) * M * points K K ((stdTorus K).τ t)⁻¹) i j =
        (character a t : K) * M i j at hc
      rw [ht1, ht2] at hc
      refine Eq.trans ?_ hc
      change diagMat K t i i * M i j * diagMat K t⁻¹ j j =
        ∑ r : Fin 3, (∑ k : Fin 3, diagMat K t i k * M k r) * diagMat K t⁻¹ r j
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · intro k _ hki; rw [diagMat_apply, ite_eq_right (Ne.symm hki), zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro r _ hrj; rw [diagMat_apply, ite_eq_right hrj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hdiag (i : Fin 3) : M i i = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := Lattice.separate (K := K) ha0
      have h1 := hact t i i
      have hcancel : diagMat K t i i * diagMat K t⁻¹ i i = 1 := by
        fin_cases i
        · simp [diagMat_apply, Pi.inv_apply]
        · simp [diagMat_apply, Pi.inv_apply]
        · simp only [diagMat_apply, ite_true, Pi.inv_apply]
          have hu : (t 0 * t 1)⁻¹ * ((t 0)⁻¹ * (t 1)⁻¹)⁻¹ = 1 := by
            rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_comm (t 1)⁻¹ (t 0)⁻¹]
            simp [mul_assoc]
          exact congrArg (fun u : Kˣ => (u : K)) hu
      rw [mul_right_comm, hcancel, one_mul] at h1
      have hc1 : (character a t : K) = (character (0 : Lattice 2) t : K) := by
        have hm := mul_right_cancel₀ hne (h1.symm.trans (one_mul (M i i)).symm)
        simpa [character] using hm
      exact ht (Units.ext hc1)
    have hne : M 0 1 ≠ 0 ∨ M 1 2 ≠ 0 ∨ M 0 2 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hv0
      apply (lieEquiv K).injective
      apply Subtype.ext
      ext i j
      rw [map_zero]
      fin_cases i <;> fin_cases j <;>
        simp [M, hdiag 0, hdiag 1, hdiag 2, hlow.1, hlow.2.1, hlow.2.2, h0.1, h0.2.1, h0.2.2]
    have match_root (b : Lattice 2) (hb : ∀ t : TorusPoints K 2, (character a t : K) = character b t) :
        a = b := by
      by_contra hab
      obtain ⟨t, ht⟩ := Lattice.separate (K := K) hab
      exact ht (Units.ext (hb t))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hne with h01 | h12 | h02
    · left
      refine match_root α₁ fun t => ?_
      have h1 := hact t 0 1
      rw [mul_right_comm, (hchar t).1] at h1
      exact mul_right_cancel₀ h01 h1.symm
    · right; left
      refine match_root α₂ fun t => ?_
      have h1 := hact t 1 2
      rw [mul_right_comm, (hchar t).2.1] at h1
      exact mul_right_cancel₀ h12 h1.symm
    · right; right
      refine match_root α₁₂ fun t => ?_
      have h1 := hact t 0 2
      rw [mul_right_comm, (hchar t).2.2] at h1
      exact mul_right_cancel₀ h02 h1.symm
  · intro ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · refine ⟨by intro h; have h0 := congrFun h (0 : Fin 2); simp [α₁] at h0,
        rootLie K (show (0 : Fin 3) ≠ 1 by decide),
        rootLie_mem_subgroupLie K (by decide), rootLie_ne_zero K _, fun t => ?_⟩
      exact (rootLie_conj_torus K _ t).trans (by rw [(hchar t).1])
    · refine ⟨by intro h; have h0 := congrFun h (0 : Fin 2); simp [α₂] at h0,
        rootLie K (show (1 : Fin 3) ≠ 2 by decide),
        rootLie_mem_subgroupLie K (by decide), rootLie_ne_zero K _, fun t => ?_⟩
      exact (rootLie_conj_torus K _ t).trans (by rw [(hchar t).2.1])
    · refine ⟨by intro h; have h0 := congrFun h (0 : Fin 2); simp [α₁₂] at h0,
        rootLie K (show (0 : Fin 3) ≠ 2 by decide),
        rootLie_mem_subgroupLie K (by decide), rootLie_ne_zero K _, fun t => ?_⟩
      exact (rootLie_conj_torus K _ t).trans (by rw [(hchar t).2.2])

private theorem coroot_proof [Infinite K] (a : Lattice 2)
    (ha : a ∈ ({α₁, α₂, α₁₂} : Finset (Lattice 2))) :
    (stdFlag K).Coroot a (corootMap a) := by
  have hc1 : corootMap α₁ = ![1, -1] := by decide
  have hc2 : corootMap α₂ = ![0, 1] := by decide
  have hc12 : corootMap α₁₂ = ![1, 0] := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · refine ⟨show Lattice.pair α₁ (corootMap α₁) = 2 by decide, s1Pt K, fun t => ?_⟩
    have h0 : (t 0 : K) ≠ 0 := (t 0).ne_zero
    have h1 : (t 1 : K) ≠ 0 := (t 1).ne_zero
    apply (points K K).injective
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change points K K ((s1Pt K)⁻¹ * (stdTorus K).τ t * s1Pt K) i j =
      points K K ((stdTorus K).τ (t * (cocharacter (corootMap α₁) (character α₁ t))⁻¹)) i j
    rw [hc1, map_mul, map_mul, map_inv, show points K K (s1Pt K) = s1Mat K from
      MulEquiv.apply_symm_apply _ _, s1Mat_inv]
    simp only [mul_apply, stdTorus_apply, diagMat_apply]
    fin_cases i <;> fin_cases j <;>
      simp [s1Mat, α₁, cocharacter, character, Fin.prod_univ_two, zpow_neg]
    field_simp [h0, h1]
  · refine ⟨show Lattice.pair α₂ (corootMap α₂) = 2 by decide, s2Pt K, fun t => ?_⟩
    have h0 : (t 0 : K) ≠ 0 := (t 0).ne_zero
    have h1 : (t 1 : K) ≠ 0 := (t 1).ne_zero
    apply (points K K).injective
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change points K K ((s2Pt K)⁻¹ * (stdTorus K).τ t * s2Pt K) i j =
      points K K ((stdTorus K).τ (t * (cocharacter (corootMap α₂) (character α₂ t))⁻¹)) i j
    rw [hc2, map_mul, map_mul, map_inv, show points K K (s2Pt K) = s2Mat K from
      MulEquiv.apply_symm_apply _ _, s2Mat_inv]
    simp only [mul_apply, stdTorus_apply, diagMat_apply]
    fin_cases i <;> fin_cases j <;>
      simp [s2Mat, α₂, cocharacter, character, Fin.prod_univ_two, pow_two] <;>
      field_simp [h0, h1]
  · refine ⟨show Lattice.pair α₁₂ (corootMap α₁₂) = 2 by decide, w0Pt K, fun t => ?_⟩
    have h0 : (t 0 : K) ≠ 0 := (t 0).ne_zero
    have h1 : (t 1 : K) ≠ 0 := (t 1).ne_zero
    apply (points K K).injective
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change points K K ((w0Pt K)⁻¹ * (stdTorus K).τ t * w0Pt K) i j =
      points K K ((stdTorus K).τ (t * (cocharacter (corootMap α₁₂) (character α₁₂ t))⁻¹)) i j
    rw [hc12, map_mul, map_mul, map_inv, show points K K (w0Pt K) = w0Mat K from
      MulEquiv.apply_symm_apply _ _, w0Mat_inv]
    simp only [mul_apply, stdTorus_apply, diagMat_apply]
    fin_cases i <;> fin_cases j <;>
      simp [w0Mat, α₁₂, cocharacter, character, Fin.prod_univ_two, pow_two] <;>
      field_simp [h0, h1]

private theorem longest_proof [Infinite K] : (stdFlag K).Longest w0Equiv := by
  refine ⟨w0Pt K, fun g => ?_, fun t => ?_⟩
  · have hmul : (w0Pt K)⁻¹ * ((w0Pt K)⁻¹ * g * w0Pt K) * w0Pt K = g := by
      apply (points K K).injective
      have hsq : w0Mat K * w0Mat K = 1 := by
        calc w0Mat K * w0Mat K = (w0Mat K)⁻¹ * w0Mat K := by rw [w0Mat_inv]
          _ = 1 := inv_mul_cancel (w0Mat K)
      simp only [map_mul, map_inv,
        show points K K (w0Pt K) = w0Mat K from MulEquiv.apply_symm_apply _ _, w0Mat_inv]
      rw [← mul_assoc, ← mul_assoc, hsq, one_mul, mul_assoc, hsq, mul_one]
    change g ∈ upperSubgroup K ↔ (w0Pt K)⁻¹ * g * w0Pt K ∈ lowerSubgroup K
    rw [lower_eq_comap, Subgroup.mem_comap, conjugate_point]
    change g ∈ upperSubgroup K ↔ (w0Pt K)⁻¹ * ((w0Pt K)⁻¹ * g * w0Pt K) * w0Pt K ∈ upperSubgroup K
    rw [hmul]
  · refine ⟨(![(t 0 * t 1)⁻¹, t 1] : TorusPoints K 2), ?_, fun a => ?_⟩
    · apply (points K K).injective
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change points K K ((w0Pt K)⁻¹ * (stdTorus K).τ t * w0Pt K) i j =
        points K K ((stdTorus K).τ _) i j
      rw [map_mul, map_mul, map_inv, show points K K (w0Pt K) = w0Mat K from
        MulEquiv.apply_symm_apply _ _, w0Mat_inv]
      simp only [mul_apply, stdTorus_apply, diagMat_apply]
      fin_cases i <;> fin_cases j <;> simp [w0Mat]
    · simp only [character, Fin.prod_univ_two, w0Equiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [zpow_neg, zpow_sub, inv_zpow, mul_zpow, mul_inv_rev]
      rw [mul_comm (t 1 ^ a 0)⁻¹ (t 0 ^ a 0)⁻¹]
      ac_rfl

private theorem cascade_proof :
    Cascade corootMap ({α₁, α₂, α₁₂} : Finset (Lattice 2)) {α₁₂} := by
  have hhigh : Highest ({α₁, α₂, α₁₂} : Finset (Lattice 2)) α₁₂ := by
    refine ⟨by simp, fun b hb hmem => ?_⟩
    let S : Finset (Lattice 2) := {α₁, α₂, α₁₂}
    have hnonneg : ∀ x : Lattice 2, x ∈ AddSubmonoid.closure (S : Set (Lattice 2)) → 0 ≤ x 0 := by
      intro x hx
      refine AddSubmonoid.closure_induction ?_ (by decide)
        (fun _ _ _ _ ha hb => add_nonneg ha hb) hx
      intro y hy
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl <;> decide
    have h0 := hnonneg (b - α₁₂) hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exfalso; exact absurd h0 (by decide)
    · exfalso; exact absurd h0 (by decide)
    · rfl
  have hfilt : ({α₁, α₂, α₁₂} : Finset (Lattice 2)).filter
      (fun b => pair b (corootMap α₁₂) = 0) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (rfl | rfl | rfl) <;> decide
  have hrest : Cascade corootMap
      (({α₁, α₂, α₁₂} : Finset (Lattice 2)).filter (fun b => pair b (corootMap α₁₂) = 0)) ∅ := by
    rw [hfilt]; exact Cascade.empty
  exact Cascade.step hhigh hrest

def stdData [Infinite K] : (stdFlag K).Data where
  roots := {α₁, α₂, α₁₂}
  positive := fun a => (positive_root_iff K a).symm
  coroot := corootMap
  reflection := coroot_proof K
  w₀ := w0Equiv
  longest := longest_proof K
  cascade := {α₁₂}
  recursion := cascade_proof

variable [Infinite K]

theorem stdData_N : (stdData K).N = 3 := by
  change ({α₁, α₂, α₁₂} : Finset (Lattice 2)).card = 3
  decide

theorem stdData_mem_Γ (x : Lattice 2) :
    x ∈ (stdData K).Γ ↔ coord0 x = 2 * coord1 x := by
  rw [(stdData K).mem_Γ]
  change x = -w0Equiv x ↔ coord0 x = 2 * coord1 x
  constructor
  · intro h
    have h1 := congrFun h 1
    change coord1 x = -(coord1 x - coord0 x) at h1
    omega
  · intro h
    funext i; fin_cases i
    · simp [w0Equiv]
    · change coord1 x = -(coord1 x - coord0 x)
      omega

theorem stdData_r : (stdData K).r = 1 := by
  change Module.finrank ℤ (stdData K).Γ = 1
  let e : (stdData K).Γ ≃ₗ[ℤ] ℤ :=
    { toFun := fun x => coord1 x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun k => ⟨(![2 * k, k] : Lattice 2), (stdData_mem_Γ K _).mpr rfl⟩
      left_inv := fun x => Subtype.ext (by
        have h : coord0 x.val = 2 * coord1 x.val := (stdData_mem_Γ K x.val).mp x.prop
        change (![2 * coord1 x.val, coord1 x.val] : Lattice 2) = x.val
        funext i; fin_cases i
        · exact h.symm
        · rfl)
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_self]

theorem stdData_D : (stdData K).D = 4 := by
  rw [Flag.Data.D, stdData_N, stdData_r]

theorem stdData_η : (stdData K).η = ![1, 0] := by
  change ∑ b ∈ ({α₁₂} : Finset (Lattice 2)), corootMap b = ![1, 0]
  rw [Finset.sum_singleton]
  decide

theorem stdData_twiceRho : (stdData K).twiceRho = ![2, 0] := by
  change ∑ b ∈ ({α₁, α₂, α₁₂} : Finset (Lattice 2)), corootMap b = ![2, 0]
  have h1 : α₁ ≠ α₂ := by decide
  have h2 : α₁ ≠ α₁₂ := by decide
  have h3 : α₂ ≠ α₁₂ := by decide
  rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton]
  funext i; fin_cases i <;> decide

theorem stdData_degree (x : Lattice 2) : (stdData K).degree x = coord0 x := by
  change Lattice.pair x (stdData K).η = coord0 x
  rw [stdData_η, Lattice.pair, Fin.sum_univ_two]
  change coord0 x * 1 + coord1 x * 0 = coord0 x
  ring

theorem stdData_height (x : Lattice 2) : (stdData K).height x = 2 * coord0 x := by
  change Lattice.pair x (stdData K).twiceRho = 2 * coord0 x
  rw [stdData_twiceRho, Lattice.pair, Fin.sum_univ_two]
  change coord0 x * 2 + coord1 x * 0 = 2 * coord0 x
  ring

theorem stdData_range_sub :
    LinearMap.range (LinearMap.id - (stdData K).w₀.toLinearMap) = (stdData K).Γ := by
  ext x
  rw [LinearMap.mem_range, stdData_mem_Γ]
  constructor
  · rintro ⟨y, rfl⟩
    change coord0 y - (-coord0 y) = 2 * (coord1 y - (coord1 y - coord0 y))
    omega
  · intro hx
    refine ⟨![coord1 x, 0], ?_⟩
    funext i; fin_cases i
    · change coord1 x - (-coord1 x) = coord0 x; omega
    · change 0 - (0 - coord1 x) = coord1 x; omega

theorem stdData_mem_Λ (x : Lattice 2) :
    x ∈ (stdData K).Λ ↔ ∃ a : ℕ, x = a • (ω₁ + ω₂) := by
  rw [(stdData K).mem_Λ, ← (stdData K).mem_Γ, stdData_mem_Γ, ω₁_add_ω₂]
  constructor
  · rintro ⟨hx, hdom⟩
    have h0 : 0 ≤ coord1 x := by
      have h := hdom α₁₂ (by change α₁₂ ∈ ({α₁, α₂, α₁₂} : Finset (Lattice 2)); simp)
      change 0 ≤ pair x (corootMap α₁₂) at h
      have hp : pair x (corootMap α₁₂) = coord0 x := by
        rw [Lattice.pair, Fin.sum_univ_two]
        change coord0 x * 1 + coord1 x * 0 = coord0 x
        ring
      omega
    refine ⟨(coord1 x).toNat, ?_⟩
    funext i; fin_cases i
    · change coord0 x = (coord1 x).toNat • (2 : ℤ); simp; omega
    · change coord1 x = (coord1 x).toNat • (1 : ℤ); simp; omega
  · rintro ⟨a, rfl⟩
    have h0 : coord0 (a • α₁₂) = 2 * (a : ℤ) := by
      change (a • α₁₂) 0 = 2 * (a : ℤ); simp [α₁₂]; ring
    have h1 : coord1 (a • α₁₂) = (a : ℤ) := by
      change (a • α₁₂) 1 = (a : ℤ); simp [α₁₂]
    refine ⟨by omega, fun b hb => ?_⟩
    change b ∈ ({α₁, α₂, α₁₂} : Finset (Lattice 2)) at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · change 0 ≤ pair (a • α₁₂) (corootMap α₁)
      rw [Lattice.pair, Fin.sum_univ_two]
      change 0 ≤ coord0 (a • α₁₂) * 1 + coord1 (a • α₁₂) * (-1)
      omega
    · change 0 ≤ pair (a • α₁₂) (corootMap α₂)
      rw [Lattice.pair, Fin.sum_univ_two]
      change 0 ≤ coord0 (a • α₁₂) * 0 + coord1 (a • α₁₂) * 1
      omega
    · change 0 ≤ pair (a • α₁₂) (corootMap α₁₂)
      rw [Lattice.pair, Fin.sum_univ_two]
      change 0 ≤ coord0 (a • α₁₂) * 1 + coord1 (a • α₁₂) * 0
      omega

def stdIndex : ℕ ≃+ ↥(stdData K).Λ where
  toFun a := ⟨a • (ω₁ + ω₂), (stdData_mem_Λ K _).mpr ⟨a, rfl⟩⟩
  invFun x := (coord1 x.val).toNat
  map_add' a b := Subtype.ext (add_nsmul (ω₁ + ω₂) a b)
  left_inv a := by
    change (coord1 (a • (ω₁ + ω₂))).toNat = a
    rw [ω₁_add_ω₂]; simp [coord1, α₁₂]
  right_inv x := by
    apply Subtype.ext
    obtain ⟨a, ha⟩ := (stdData_mem_Λ K x.val).mp x.prop
    change ((coord1 x.val).toNat • (ω₁ + ω₂) : Lattice 2) = x.val
    rw [ha, ω₁_add_ω₂]; simp [coord1, α₁₂]

theorem stdData_degree_multiple (a : ℕ) :
    (stdData K).degree (a • (ω₁ + ω₂)) = 2 * (a : ℤ) := by
  rw [stdData_degree, ω₁_add_ω₂]; simp [coord0, α₁₂]; ring

theorem stdData_height_multiple (a : ℕ) :
    (stdData K).height (a • (ω₁ + ω₂)) = 4 * (a : ℤ) := by
  rw [stdData_height, ω₁_add_ω₂]; simp [coord0, α₁₂]; ring

section AlgClosed
variable [IsAlgClosed K]

theorem stdData_f : (stdData K).f = 0 :=
  ((stdData K).orbit_defect (reductive K)).zero.mpr (stdData_range_sub K)

theorem stdData_t₀ : (stdData K).t₀ = 1 := by
  have h := ((stdData K).orbit_defect (reductive K)).rank
  rw [stdData_f, stdData_r, zero_add] at h
  exact h

theorem odd_cohomology_vanishes :
    (∀ q : ℕ, Odd q → (group K).Hq q = ⊥) ∧
    (∀ q : ℕ, Odd q → (group K).FirstExtq q = ⊥) := by
  have hp := (stdData K).parity_at (reductive K)
  have heven : ∀ x : (stdFlag K).P, x ∈ (stdData K).Γ → Even ((stdData K).height x) := by
    intro x _
    rw [stdData_height]
    exact ⟨coord0 x, by ring⟩
  exact ⟨hp.cup_odd.mpr heven, hp.ext_odd.mpr heven⟩

end AlgClosed

end
end CharTwo.SL3
