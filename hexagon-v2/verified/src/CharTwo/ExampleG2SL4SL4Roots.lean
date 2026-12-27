import CharTwo.ExampleG2SL4SL4Flag
import CharTwo.DegreeTableA
import CharTwo.DegreeTableG2
import CharTwo.VertexOrbitOpen

/-!
# Root datum `A₃` for `SL₄` and exact lattice invariants for types `G₂` and `A₃`

1. Constructs `SL4.stdData K : (SL4.stdFlag K).Data` over any infinite characteristic-two
   field `K`, proves `HasType (stdData K) (DegreeTable.typeA 3)` and `SimplyConnected`.
2. Proves the exact lattice invariants:
   - Type `G₂` (`HasType d typeG2` with `SimplyConnected` or equivalently `IsAdjoint`):
     `N = 6`, `r = 2`, `D = 8`, `t₀ = 0`, `f = 2`, and `Nonempty (SimplyConnected ht) ↔ IsAdjoint d`.
   - Simply connected type `A₃` (and concretely `SL₄`):
     `N = 6`, `r = 2`, `D = 8`, `t₀ = 1`, `f = 1`.
-/
namespace CharTwo.G2SL4.SL4
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice Polynomial CharTwo.DegreeTable

/-- Fundamental weights `ω₀, ω₁, ω₂` and positive roots of `SL₄` in the rank-3 torus lattice. -/
def α₀ : Lattice 3 := ![1, -1, 0]
def α₁ : Lattice 3 := ![0, 1, -1]
def α₂ : Lattice 3 := ![1, 1, 2]
def α₀₁ : Lattice 3 := ![1, 0, -1]
def α₁₂ : Lattice 3 := ![1, 2, 1]
def α₀₁₂ : Lattice 3 := ![2, 1, 1]

def ω₀ : Lattice 3 := ![1, 0, 0]
def ω₁ : Lattice 3 := ![1, 1, 0]
def ω₂ : Lattice 3 := ![1, 1, 1]

def posRoots : Finset (Lattice 3) := {α₀, α₁, α₂, α₀₁, α₁₂, α₀₁₂}

private theorem posRoots_simple_not_sum :
    ∀ a ∈ ({α₀, α₁, α₂} : Finset (Lattice 3)),
      ∀ b ∈ posRoots, ∀ c ∈ posRoots, b + c ≠ a := by decide

private theorem posRoots_simple_idx_left (i : Fin 3) :
    (if ![α₀, α₁, α₂] i = α₀ then (0 : Fin 3)
      else if ![α₀, α₁, α₂] i = α₁ then 1 else 2) = i := by
  fin_cases i <;> decide

private theorem posRoots_simple_idx_right :
    ∀ a ∈ ({α₀, α₁, α₂} : Finset (Lattice 3)),
      ![α₀, α₁, α₂] (if a = α₀ then (0 : Fin 3) else if a = α₁ then 1 else 2) = a := by
  decide

def corootMap : Lattice 3 → Lattice 3 := fun a =>
  if a = α₀ then ![1, -1, 0]
  else if a = α₁ then ![0, 1, -1]
  else if a = α₂ then ![0, 0, 1]
  else if a = α₀₁ then ![1, 0, -1]
  else if a = α₁₂ then ![0, 1, 0]
  else ![1, 0, 0]

def w0Equiv : Lattice 3 ≃ₗ[ℤ] Lattice 3 where
  toFun x := ![-x 0, x 2 - x 0, x 1 - x 0]
  map_add' x y := by funext i; fin_cases i <;> simp <;> omega
  map_smul' c x := by funext i; fin_cases i <;> simp <;> ring
  invFun x := ![-x 0, x 2 - x 0, x 1 - x 0]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

variable (K : Type) [Field K] [CharP K 2]

def rootLie {i j : Fin 4} (hij : i ≠ j) : (group K).lie :=
  (lieEquiv K).symm ⟨Matrix.single i j 1, by
    rw [mem_sl4, Matrix.trace, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp⟩

theorem lieEquiv_rootLie {i j : Fin 4} (hij : i ≠ j) :
    (lieEquiv K (rootLie K hij)).val = Matrix.single i j 1 :=
  congrArg Subtype.val ((lieEquiv K).apply_symm_apply _)

theorem rootLie_ne_zero {i j : Fin 4} (hij : i ≠ j) : rootLie K hij ≠ 0 := by
  intro h
  have h1 := congrArg (fun v => (lieEquiv K v).val i j) h
  rw [lieEquiv_rootLie, map_zero] at h1
  simp at h1

theorem rootLie_conj_torus {i j : Fin 4} (hij : i ≠ j) (t : TorusPoints K 3) :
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
  change ∑ r : Fin 4, (∑ k : Fin 4, diagMat K t a k * Matrix.single i j (1 : K) k r) *
      diagMat K t⁻¹ r b = (diagMat K t i i * diagMat K t⁻¹ j j) • Matrix.single i j (1 : K) a b
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp only [Matrix.single_apply, smul_eq_mul]
      by_cases h : i = a ∧ j = b
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [h]
    · intro k _ hka; rw [diagMat_apply, ite_eq_right (Ne.symm hka), zero_mul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro r _ hrb; rw [diagMat_apply, ite_eq_right hrb, mul_zero]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private theorem rootLie_mem_subgroupLie [Infinite K] {i j : Fin 4} (hlt : i < j) :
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
    rw [Matrix.trace, Fin.sum_univ_four]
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

omit [CharP K 2] in
private theorem rootChar_eq (t : TorusPoints K 3) :
    diagMat K t 0 0 * diagMat K t⁻¹ 1 1 = (character α₀ t : K) ∧
    diagMat K t 1 1 * diagMat K t⁻¹ 2 2 = (character α₁ t : K) ∧
    diagMat K t 2 2 * diagMat K t⁻¹ 3 3 = (character α₂ t : K) ∧
    diagMat K t 0 0 * diagMat K t⁻¹ 2 2 = (character α₀₁ t : K) ∧
    diagMat K t 1 1 * diagMat K t⁻¹ 3 3 = (character α₁₂ t : K) ∧
    diagMat K t 0 0 * diagMat K t⁻¹ 3 3 = (character α₀₁₂ t : K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [diagMat_apply, character, Fin.prod_univ_three, α₀, zpow_neg, Pi.inv_apply]
  · simp [diagMat_apply, character, Fin.prod_univ_three, α₁, zpow_neg, Pi.inv_apply]
  · simp only [diagMat_apply, ite_true, character, Fin.prod_univ_three, α₂, Units.val_mul]
    simp [Pi.inv_apply, pow_two]; ring
  · simp [diagMat_apply, character, Fin.prod_univ_three, α₀₁, zpow_neg, Pi.inv_apply]
  · simp only [diagMat_apply, ite_true, character, Fin.prod_univ_three, α₁₂, Units.val_mul]
    simp [Pi.inv_apply, pow_two]; ring
  · simp only [diagMat_apply, ite_true, character, Fin.prod_univ_three, α₀₁₂, Units.val_mul]
    simp [Pi.inv_apply, pow_two]; ring

theorem positive_root_iff [Infinite K] (a : Lattice 3) :
    (stdFlag K).PositiveRoot a ↔ a ∈ posRoots := by
  constructor
  · rintro ⟨ha0, v, hvB, hv0, hconj⟩
    let M := (lieEquiv K v).val
    have hlow : ∀ i j : Fin 4, j < i → M i j = 0 :=
      fun i j hji => hvB (entry K i j) (fun b hb => hb i j hji)
    have hact (t : TorusPoints K 3) (i j : Fin 4) :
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
        ∑ r : Fin 4, (∑ k : Fin 4, diagMat K t i k * M k r) * diagMat K t⁻¹ r j
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · intro k _ hki; rw [diagMat_apply, ite_eq_right (Ne.symm hki), zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro r _ hrj; rw [diagMat_apply, ite_eq_right hrj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hdiag (i : Fin 4) : M i i = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := Lattice.separate (K := K) ha0
      have h1 := hact t i i
      have hcancel : diagMat K t i i * diagMat K t⁻¹ i i = 1 := by
        have hmul : diagMat K t * diagMat K t⁻¹ = 1 := by
          change diagHom K t * diagHom K t⁻¹ = 1
          rw [← map_mul, mul_inv_cancel, map_one]
        have hm := congrArg (fun N : Mat K => N i i) hmul
        change (∑ k : Fin 4, diagMat K t i k * diagMat K t⁻¹ k i) =
          (1 : Matrix (Fin 4) (Fin 4) K) i i at hm
        rw [Finset.sum_eq_single i, Matrix.one_apply_eq] at hm
        · exact hm
        · intro k _ hki; rw [diagMat_apply, ite_eq_right (Ne.symm hki), zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [mul_right_comm, hcancel, one_mul] at h1
      have hc1 : (character a t : K) = (character (0 : Lattice 3) t : K) := by
        have hm := mul_right_cancel₀ hne (h1.symm.trans (one_mul (M i i)).symm)
        simpa [character] using hm
      exact ht (Units.ext hc1)
    have hne : ∃ i j : Fin 4, i < j ∧ M i j ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hv0
      apply (lieEquiv K).injective
      apply Subtype.ext
      ext i j
      rw [map_zero]
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact h0 i j hij
      · exact hdiag i
      · exact hlow i j hji
    have match_root (b : Lattice 3) (hb : ∀ t : TorusPoints K 3, (character a t : K) = character b t) :
        a = b := by
      by_contra hab
      obtain ⟨t, ht⟩ := Lattice.separate (K := K) hab
      exact ht (Units.ext (hb t))
    obtain ⟨i, j, hij, hMij⟩ := hne
    have hstep (b : Lattice 3) (hb : ∀ t, diagMat K t i i * diagMat K t⁻¹ j j = character b t) :
        a = b := match_root b fun t => by
      have h1 := hact t i j
      rw [mul_right_comm, hb t] at h1
      exact mul_right_cancel₀ hMij h1.symm
    fin_cases i <;> fin_cases j <;> simp at hij
    · rw [hstep α₀ fun t => (rootChar_eq K t).1]; decide
    · rw [hstep α₀₁ fun t => (rootChar_eq K t).2.2.2.1]; decide
    · rw [hstep α₀₁₂ fun t => (rootChar_eq K t).2.2.2.2.2]; decide
    · rw [hstep α₁ fun t => (rootChar_eq K t).2.1]; decide
    · rw [hstep α₁₂ fun t => (rootChar_eq K t).2.2.2.2.1]; decide
    · rw [hstep α₂ fun t => (rootChar_eq K t).2.2.1]; decide
  · intro ha
    have mk_root {i j : Fin 4} (hlt : i < j) {b : Lattice 3} (hb0 : b ≠ 0)
        (hb : ∀ t, diagMat K t i i * diagMat K t⁻¹ j j = character b t) :
        (stdFlag K).PositiveRoot b :=
      ⟨hb0, rootLie K (ne_of_lt hlt), rootLie_mem_subgroupLie K hlt, rootLie_ne_zero K _,
        fun t => (rootLie_conj_torus K _ t).trans (by rw [hb t])⟩
    simp only [posRoots, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mk_root (show (0 : Fin 4) < 1 by decide) (by decide) (fun t => (rootChar_eq K t).1)
    · exact mk_root (show (1 : Fin 4) < 2 by decide) (by decide) (fun t => (rootChar_eq K t).2.1)
    · exact mk_root (show (2 : Fin 4) < 3 by decide) (by decide) (fun t => (rootChar_eq K t).2.2.1)
    · exact mk_root (show (0 : Fin 4) < 2 by decide) (by decide) (fun t => (rootChar_eq K t).2.2.2.1)
    · exact mk_root (show (1 : Fin 4) < 3 by decide) (by decide) (fun t => (rootChar_eq K t).2.2.2.2.1)
    · exact mk_root (show (0 : Fin 4) < 3 by decide) (by decide) (fun t => (rootChar_eq K t).2.2.2.2.2)

private theorem permPt_conj_diag (σ : Equiv.Perm (Fin 4)) (t : TorusPoints K 3) (i j : Fin 4) :
    points K K ((permPt K σ)⁻¹ * (stdTorus K).τ t * permPt K σ) i j =
      diagMat K t (σ⁻¹ i) (σ⁻¹ j) := by
  rw [map_mul, map_mul, map_inv, permPt, MulEquiv.apply_symm_apply, permMat_inv]
  change ∑ r : Fin 4, (∑ k : Fin 4, permMat K σ⁻¹ i k * points K K ((stdTorus K).τ t) k r) *
      permMat K σ r j = _
  rw [Finset.sum_eq_single (σ⁻¹ j)]
  · rw [Finset.sum_eq_single (σ⁻¹ i)]
    · have hσj : j = σ (σ⁻¹ j) := (σ.apply_symm_apply j).symm
      rw [permMat_apply, permMat_apply, ite_eq_left rfl,
        ite_eq_left hσj, one_mul, mul_one, stdTorus_apply]
    · intro k _ hk; rw [permMat_apply, ite_eq_right hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    have hne : j ≠ σ r := fun h => hr (by rw [h]; exact (σ.symm_apply_apply r).symm)
    rw [permMat_apply, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem coroot_proof [Infinite K] (a : Lattice 3) (ha : a ∈ posRoots) :
    (stdFlag K).Coroot a (corootMap a) := by
  have swap_inv (u v : Fin 4) : (Equiv.swap u v)⁻¹ = Equiv.swap u v := Equiv.swap_inv u v
  have hc0 : corootMap α₀ = ![1, -1, 0] := by decide
  have hc1 : corootMap α₁ = ![0, 1, -1] := by decide
  have hc2 : corootMap α₂ = ![0, 0, 1] := by decide
  have hc01 : corootMap α₀₁ = ![1, 0, -1] := by decide
  have hc12 : corootMap α₁₂ = ![0, 1, 0] := by decide
  have hc012 : corootMap α₀₁₂ = ![1, 0, 0] := by decide
  simp only [posRoots, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨show Lattice.pair α₀ (corootMap α₀) = 2 by decide, permPt K (Equiv.swap 0 1), fun t => ?_⟩
    have h0 := (t 0).ne_zero; have h1 := (t 1).ne_zero; have h2 := (t 2).ne_zero
    apply (points K K).injective; apply Matrix.SpecialLinearGroup.ext; intro i j
    rw [permPt_conj_diag, swap_inv, stdTorus_apply, hc0]
    fin_cases i <;> fin_cases j <;>
      simp [diagMat_apply, α₀, cocharacter, character, Fin.prod_univ_three, zpow_neg,
        Equiv.swap_apply_def]
    field_simp [h0, h1, h2]
  · refine ⟨show Lattice.pair α₁ (corootMap α₁) = 2 by decide, permPt K (Equiv.swap 1 2), fun t => ?_⟩
    have h0 := (t 0).ne_zero; have h1 := (t 1).ne_zero; have h2 := (t 2).ne_zero
    apply (points K K).injective; apply Matrix.SpecialLinearGroup.ext; intro i j
    rw [permPt_conj_diag, swap_inv, stdTorus_apply, hc1]
    fin_cases i <;> fin_cases j <;>
      simp [diagMat_apply, α₁, cocharacter, character, Fin.prod_univ_three, zpow_neg,
        Equiv.swap_apply_def]
    field_simp [h0, h1, h2]
  · refine ⟨show Lattice.pair α₂ (corootMap α₂) = 2 by decide, permPt K (Equiv.swap 2 3), fun t => ?_⟩
    have h0 := (t 0).ne_zero; have h1 := (t 1).ne_zero; have h2 := (t 2).ne_zero
    apply (points K K).injective; apply Matrix.SpecialLinearGroup.ext; intro i j
    rw [permPt_conj_diag, swap_inv, stdTorus_apply, hc2]
    fin_cases i <;> fin_cases j <;>
      simp [diagMat_apply, α₂, cocharacter, character, Fin.prod_univ_three, pow_two,
        Equiv.swap_apply_def] <;>
      field_simp [h0, h1, h2]
  · refine ⟨show Lattice.pair α₀₁ (corootMap α₀₁) = 2 by decide, permPt K (Equiv.swap 0 2), fun t => ?_⟩
    have h0 := (t 0).ne_zero; have h1 := (t 1).ne_zero; have h2 := (t 2).ne_zero
    apply (points K K).injective; apply Matrix.SpecialLinearGroup.ext; intro i j
    rw [permPt_conj_diag, swap_inv, stdTorus_apply, hc01]
    fin_cases i <;> fin_cases j <;>
      simp [diagMat_apply, α₀₁, cocharacter, character, Fin.prod_univ_three, zpow_neg,
        Equiv.swap_apply_def]
    field_simp [h0, h1, h2]
  · refine ⟨show Lattice.pair α₁₂ (corootMap α₁₂) = 2 by decide, permPt K (Equiv.swap 1 3), fun t => ?_⟩
    have h0 := (t 0).ne_zero; have h1 := (t 1).ne_zero; have h2 := (t 2).ne_zero
    apply (points K K).injective; apply Matrix.SpecialLinearGroup.ext; intro i j
    rw [permPt_conj_diag, swap_inv, stdTorus_apply, hc12]
    fin_cases i <;> fin_cases j <;>
      simp [diagMat_apply, α₁₂, cocharacter, character, Fin.prod_univ_three, pow_two,
        Equiv.swap_apply_def] <;>
      field_simp [h0, h1, h2]
  · refine ⟨show Lattice.pair α₀₁₂ (corootMap α₀₁₂) = 2 by decide, permPt K (Equiv.swap 0 3), fun t => ?_⟩
    have h0 := (t 0).ne_zero; have h1 := (t 1).ne_zero; have h2 := (t 2).ne_zero
    apply (points K K).injective; apply Matrix.SpecialLinearGroup.ext; intro i j
    rw [permPt_conj_diag, swap_inv, stdTorus_apply, hc012]
    fin_cases i <;> fin_cases j <;>
      simp [diagMat_apply, α₀₁₂, cocharacter, character, Fin.prod_univ_three, pow_two,
        Equiv.swap_apply_def] <;>
      field_simp [h0, h1, h2]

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
  · refine ⟨(![(t 0 * t 1 * t 2)⁻¹, t 2, t 1] : TorusPoints K 3), ?_, fun a => ?_⟩
    · apply (points K K).injective
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change points K K ((permPt K w0Perm)⁻¹ * (stdTorus K).τ t * permPt K w0Perm) i j =
        points K K ((stdTorus K).τ _) i j
      rw [permPt_conj_diag, w0Perm_inv, stdTorus_apply]
      fin_cases i <;> fin_cases j <;> simp [diagMat_apply, w0Perm]
    · simp only [character, Fin.prod_univ_three, w0Equiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [zpow_neg, zpow_sub, zpow_sub, inv_zpow, mul_zpow, mul_zpow, mul_inv_rev, mul_inv_rev]
      ac_rfl

private theorem cascade_proof :
    Lattice.Cascade corootMap posRoots ({α₀₁₂, α₁} : Finset (Lattice 3)) := by
  have hhigh1 : Lattice.Highest posRoots α₀₁₂ := by
    refine ⟨by decide, fun b hb hmem => ?_⟩
    have hnonneg : ∀ x : Lattice 3, x ∈ AddSubmonoid.closure (posRoots : Set (Lattice 3)) → 0 ≤ x 0 := by
      intro x hx
      refine AddSubmonoid.closure_induction ?_ (by decide)
        (fun _ _ _ _ ha hb => add_nonneg ha hb) hx
      intro y hy
      simp only [posRoots, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h0 := hnonneg (b - α₀₁₂) hmem
    simp only [posRoots, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; exact absurd h0 (by decide)
    · exfalso; exact absurd h0 (by decide)
    · exfalso; exact absurd h0 (by decide)
    · exfalso; exact absurd h0 (by decide)
    · exfalso; exact absurd h0 (by decide)
    · rfl
  have hfilt1 : posRoots.filter (fun b => pair b (corootMap α₀₁₂) = 0) = {α₁} := by
    ext b
    simp only [Finset.mem_filter, posRoots, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hp⟩ <;> first | rfl | (exfalso; revert hp; decide)
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by decide⟩
  have hhigh2 : Lattice.Highest ({α₁} : Finset (Lattice 3)) α₁ :=
    ⟨Finset.mem_singleton_self _, fun b hb _ => Finset.mem_singleton.mp hb⟩
  have hfilt2 : ({α₁} : Finset (Lattice 3)).filter (fun b => pair b (corootMap α₁) = 0) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl; decide
  refine Lattice.Cascade.step hhigh1 ?_
  rw [hfilt1]
  change Lattice.Cascade corootMap {α₁} (insert α₁ ∅)
  refine Lattice.Cascade.step hhigh2 ?_
  rw [hfilt2]
  exact Lattice.Cascade.empty

def stdData [Infinite K] : (stdFlag K).Data where
  roots := posRoots
  positive := fun a => (positive_root_iff K a).symm
  coroot := corootMap
  reflection := coroot_proof K
  w₀ := w0Equiv
  longest := longest_proof K
  cascade := {α₀₁₂, α₁}
  recursion := cascade_proof

/-! ### `HasType (stdData K) (typeA 3)` and `SimplyConnected` -/

private theorem simpleRoots_posRoots [Infinite K] :
    Flag.Data.simpleRoots (F := stdFlag K) posRoots = {α₀, α₁, α₂} := by
  have hsum01 : α₀ + α₁ = α₀₁ := by funext i; fin_cases i <;> decide
  have hsum12 : α₁ + α₂ = α₁₂ := by funext i; fin_cases i <;> decide
  have hsum012 : α₀ + α₁₂ = α₀₁₂ := by funext i; fin_cases i <;> decide
  ext a
  rw [Flag.Data.mem_simpleRoots]
  simp only [posRoots, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hnot⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exfalso; exact hnot α₀ (Or.inl rfl) α₁ (Or.inr (Or.inl rfl)) hsum01
    · exfalso; exact hnot α₁ (Or.inr (Or.inl rfl)) α₂ (Or.inr (Or.inr (Or.inl rfl))) hsum12
    · exfalso; exact hnot α₀ (Or.inl rfl) α₁₂ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hsum012
  · intro ha
    have ha_mem : a ∈ ({α₀, α₁, α₂} : Finset (Lattice 3)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact ha
    have ha_pos : a ∈ posRoots := by
      rcases ha with rfl | rfl | rfl <;> simp [posRoots]
    refine ⟨by simpa only [posRoots, Finset.mem_insert, Finset.mem_singleton] using ha_pos,
      fun b hb c hc hsum => posRoots_simple_not_sum a ha_mem b
        (by simpa only [posRoots, Finset.mem_insert, Finset.mem_singleton] using hb) c
        (by simpa only [posRoots, Finset.mem_insert, Finset.mem_singleton] using hc) hsum⟩

def stdData_hasType [Infinite K] : HasType (stdData K) (typeA 3) where
  simpleEquiv :=
    { toFun := fun i =>
        ⟨![α₀, α₁, α₂] i, by
          change ![α₀, α₁, α₂] i ∈ Flag.Data.simpleRoots (F := stdFlag K) posRoots
          rw [simpleRoots_posRoots]
          fin_cases i <;> simp⟩
      invFun := fun a =>
        if (a.val : Lattice 3) = α₀ then 0 else if (a.val : Lattice 3) = α₁ then 1 else 2
      left_inv := posRoots_simple_idx_left
      right_inv := fun a => Subtype.ext (posRoots_simple_idx_right a.val
        (simpleRoots_posRoots K ▸ a.property)) }
  cartan i j := by
    change pair (![α₀, α₁, α₂] i) (corootMap (![α₀, α₁, α₂] j)) = cartanA 3 i j
    fin_cases i <;> fin_cases j <;> decide

def stdData_simplyConnected [Infinite K] : SimplyConnected (stdData_hasType K) where
  omega := ![ω₀, ω₁, ω₂]
  pair_omega i j := by
    change pair (![ω₀, ω₁, ω₂] i) (corootMap (![α₀, α₁, α₂] j)) = if i = j then 1 else 0
    fin_cases i <;> fin_cases j <;> decide
  span_omega := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (x 0 - x 1) • ω₀ + (x 1 - x 2) • ω₁ + x 2 • ω₂ := by
      funext i; fin_cases i <;> simp [ω₀, ω₁, ω₂]
    rw [hx]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0 : Fin 3), rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : Fin 3), rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(2 : Fin 3), rfl⟩)

end
end CharTwo.G2SL4.SL4

namespace CharTwo.G2SL4
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Flag CharTwo.Lattice CharTwo.DegreeTable

section GeneralLatticeInvariants
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- For type `G₂`, the Cartan matrix has determinant `1`, so the root lattice equals
the weight lattice: `SimplyConnected` is equivalent to `IsAdjoint`. -/
theorem simplyConnected_iff_isAdjoint_G2 (red : G.Reductive) (ht : HasType d typeG2) :
    Nonempty (SimplyConnected ht) ↔ IsAdjoint d := by
  constructor
  · rintro ⟨sc⟩
    rw [IsAdjoint, eq_top_iff]
    intro x _
    have hω0 : sc.omega 0 = (2 : ℤ) • ht.simple 0 + ht.simple 1 := by
      apply sc.weightEquiv.injective; funext j
      rw [sc.weightEquiv_omega, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sc.weightEquiv_apply, sc.weightEquiv_apply]
      have hc0 := ht.cartan 0 j; have hc1 := ht.cartan 1 j
      change pair (ht.simple 0) (ht.simpleCoroot j) = typeG2.C 0 j at hc0
      change pair (ht.simple 1) (ht.simpleCoroot j) = typeG2.C 1 j at hc1
      rw [hc0, hc1]
      fin_cases j <;> decide
    have hω1 : sc.omega 1 = (3 : ℤ) • ht.simple 0 + (2 : ℤ) • ht.simple 1 := by
      apply sc.weightEquiv.injective; funext j
      rw [sc.weightEquiv_omega, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, sc.weightEquiv_apply, sc.weightEquiv_apply]
      have hc0 := ht.cartan 0 j; have hc1 := ht.cartan 1 j
      change pair (ht.simple 0) (ht.simpleCoroot j) = typeG2.C 0 j at hc0
      change pair (ht.simple 1) (ht.simpleCoroot j) = typeG2.C 1 j at hc1
      rw [hc0, hc1]
      fin_cases j <;> decide
    have hx : x ∈ Submodule.span ℤ (Set.range sc.omega) := by rw [sc.span_omega]; trivial
    refine Submodule.span_le.mpr ?_ hx
    rintro _ ⟨i, rfl⟩
    have h0 : ht.simple 0 ∈ Submodule.span ℤ (d.roots : Set F.P) :=
      Submodule.subset_span (ht.simple_mem_roots 0)
    have h1 : ht.simple 1 ∈ Submodule.span ℤ (d.roots : Set F.P) :=
      Submodule.subset_span (ht.simple_mem_roots 1)
    fin_cases i
    · change sc.omega 0 ∈ Submodule.span ℤ (d.roots : Set F.P)
      rw [hω0]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) h1
    · change sc.omega 1 ∈ Submodule.span ℤ (d.roots : Set F.P)
      rw [hω1]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  · intro hadj
    let ω : Fin 2 → F.P := ![(2 : ℤ) • ht.simple 0 + ht.simple 1,
      (3 : ℤ) • ht.simple 0 + (2 : ℤ) • ht.simple 1]
    refine ⟨⟨ω, fun i j => ?_, ?_⟩⟩
    · have hc0 := ht.cartan 0 j; have hc1 := ht.cartan 1 j
      change pair (ht.simple 0) (ht.simpleCoroot j) = typeG2.C 0 j at hc0
      change pair (ht.simple 1) (ht.simpleCoroot j) = typeG2.C 1 j at hc1
      fin_cases i
      · change pair ((2 : ℤ) • ht.simple 0 + ht.simple 1) (ht.simpleCoroot j) = _
        rw [Lattice.add_pair, Lattice.smul_pair, hc0, hc1]
        fin_cases j <;> decide
      · change pair ((3 : ℤ) • ht.simple 0 + (2 : ℤ) • ht.simple 1) (ht.simpleCoroot j) = _
        rw [Lattice.add_pair, Lattice.smul_pair, Lattice.smul_pair, hc0, hc1]
        fin_cases j <;> decide
    · rw [eq_top_iff]
      intro x _
      have hx : x ∈ Submodule.span ℤ (d.roots : Set F.P) := by rw [hadj]; trivial
      have hle : Submodule.span ℤ (d.roots : Set F.P) ≤ Submodule.span ℤ (Set.range ω) := by
        refine Submodule.span_le.mpr fun r hr => ?_
        obtain ⟨y, _, rfl⟩ := (ht.mem_roots_iff red r).mp hr
        change ∑ i : Fin 2, y i • ht.simple i ∈ Submodule.span ℤ (Set.range ω)
        have hs0 : ht.simple 0 = (2 : ℤ) • ω 0 - ω 1 := by
          simp only [ω, Matrix.cons_val_zero, Matrix.cons_val_one]; abel
        have hs1 : ht.simple 1 = (-3 : ℤ) • ω 0 + (2 : ℤ) • ω 1 := by
          simp only [ω, Matrix.cons_val_zero, Matrix.cons_val_one]; abel
        have hw0 : ω 0 ∈ Submodule.span ℤ (Set.range ω) := Submodule.subset_span ⟨0, rfl⟩
        have hw1 : ω 1 ∈ Submodule.span ℤ (Set.range ω) := Submodule.subset_span ⟨1, rfl⟩
        rw [Fin.sum_univ_two, hs0, hs1]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hw0) hw1))
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hw0)
            (Submodule.smul_mem _ _ hw1)))
      exact hle hx

/-- Exact lattice invariants for ANY connected reductive group of type `G₂`:
`N = 6`, `r = 2`, `D = 8`, `t₀ = 0`, and defect **`f = 2`**. -/
theorem typeG2_invariants (red : G.Reductive) (ht : HasType d typeG2) (sc : SimplyConnected ht) :
    d.N = 6 ∧ d.r = 2 ∧ d.D = 8 ∧ d.t₀ = 0 ∧ d.f = 2 := by
  have hN : d.N = 6 := (ht.N_eq red).trans typeG2_N
  have hr : d.r = 2 := (sc.r_eq red).trans (by decide : typeG2.orbitCount = 2)
  have hD : d.D = 8 := by rw [Flag.Data.D, hN, hr]
  have hw0 : ∀ a : F.P, d.w₀ a = -a := by
    intro a
    have ha : a ∈ Submodule.span ℤ (Set.range sc.omega) := by rw [sc.span_omega]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [sc.w₀_omega red i, typeG2_opp]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
    | smul k x _ hx => rw [map_smul, hx, smul_neg]
  have hopp0 : d.orbitOpp (ZMod 2) = 0 := by
    apply LinearMap.ext
    intro v
    obtain ⟨a, rfl⟩ : ∃ a : F.P, (fun i => (a i : ZMod 2)) = v :=
      ⟨fun i => (v i).val, funext fun i => by simp⟩
    rw [d.orbitOpp_cast (ZMod 2) a, LinearMap.zero_apply]
    funext i
    rw [Pi.zero_apply, hw0 a, sub_neg_eq_add, Pi.add_apply, Int.cast_add]
    exact CharTwo.add_self_eq_zero _
  have ht0 : d.t₀ = 0 := by
    rw [Flag.Data.t₀, hopp0, LinearMap.range_zero, finrank_bot]
  have hf : d.f = 2 := by
    rw [Flag.Data.f, hr, ht0]
  exact ⟨hN, hr, hD, ht0, hf⟩

/-- Exact lattice invariants for ANY simply connected reductive group of type `A₃`:
`N = 6`, `r = 2`, `D = 8`, `t₀ = 1`, and defect **`f = 1`**. -/
theorem typeA3_sc_invariants (red : G.Reductive) (ht : HasType d (typeA 3))
    (sc : SimplyConnected ht) :
    d.N = 6 ∧ d.r = 2 ∧ d.D = 8 ∧ d.t₀ = 1 ∧ d.f = 1 := by
  have hN : d.N = 6 := (ht.N_eq red).trans (by decide : (typeA 3).N = 6)
  have hr : d.r = 2 := (sc.r_eq red).trans (by rw [typeA_orbitCount])
  have hD : d.D = 8 := by rw [Flag.Data.D, hN, hr]
  let M : Matrix (Fin 3) (Fin F.rank) ℤ := LinearMap.toMatrix' sc.weightEquiv.toLinearMap
  let M_inv : Matrix (Fin F.rank) (Fin 3) ℤ := LinearMap.toMatrix' sc.weightEquiv.symm.toLinearMap
  have hMM : M * M_inv = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hMM' : M_inv * M = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  let e : (Fin F.rank → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    LinearEquiv.ofLinearMap
      ((M.map (Int.castRingHom (ZMod 2))).mulVecLin)
      ((M_inv.map (Int.castRingHom (ZMod 2))).mulVecLin)
      (by
        rw [← Matrix.mulVecLin_mul, ← Matrix.map_mul, hMM,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.mulVecLin_one])
      (by
        rw [← Matrix.mulVecLin_mul, ← Matrix.map_mul, hMM',
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.mulVecLin_one])
  have he_cast (a : F.P) :
      e (fun i => (a i : ZMod 2)) = fun j => (sc.weightEquiv a j : ZMod 2) := by
    change (M.map (Int.castRingHom (ZMod 2))).mulVec (fun i => (a i : ZMod 2)) = _
    funext j
    have hmul : (M.mulVec a) j = sc.weightEquiv a j :=
      congrFun (LinearMap.toMatrix'_mulVec sc.weightEquiv.toLinearMap a) j
    rw [← hmul]
    change ∑ i, (M j i : ZMod 2) * (a i : ZMod 2) = ((∑ i, M j i * a i : ℤ) : ZMod 2)
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun _ _ => (Int.cast_mul _ _).symm
  let v₀ : Fin 3 → ZMod 2 := ![1, 0, 1]
  have hv₀_ne : v₀ ≠ 0 := by intro h; have := congrFun h 0; simp [v₀] at this
  have hrange : (LinearMap.range (d.orbitOpp (ZMod 2))).map e.toLinearMap =
      Submodule.span (ZMod 2) {v₀} := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      obtain ⟨a, rfl⟩ : ∃ a : F.P, (fun i => (a i : ZMod 2)) = v :=
        ⟨fun i => (v i).val, funext fun i => by simp⟩
      change e (d.orbitOpp (ZMod 2) (fun i => (a i : ZMod 2))) ∈ _
      rw [d.orbitOpp_cast (ZMod 2) a, he_cast]
      have hsub : sc.weightEquiv (a - d.w₀ a) =
          ![sc.weightEquiv a 0 + sc.weightEquiv a 2, 2 * sc.weightEquiv a 1,
            sc.weightEquiv a 2 + sc.weightEquiv a 0] := by
        have hw : ∀ j : Fin 3, sc.weightEquiv (d.w₀ a) j = -sc.weightEquiv a ((typeA 3).opp j) := by
          intro j
          have h1 := sc.weightEquiv_apply (d.w₀ a) j
          have h2 := ht.pair_neg_w₀_simpleCoroot red a j
          rw [Lattice.neg_pair] at h2
          rw [h1, sc.weightEquiv_apply]; omega
        funext j
        rw [map_sub, Pi.sub_apply, hw j]
        fin_cases j
        · simp [typeA, oppA]
        · simp [typeA, oppA]; ring
        · simp [typeA, oppA]
      rw [Submodule.mem_span_singleton]
      refine ⟨(sc.weightEquiv a 0 + sc.weightEquiv a 2 : ZMod 2), ?_⟩
      funext j
      rw [hsub]
      fin_cases j
      · simp [v₀]
      · change ((sc.weightEquiv a 0 : ZMod 2) + (sc.weightEquiv a 2 : ZMod 2)) * (0 : ZMod 2) =
          ((2 * sc.weightEquiv a 1 : ℤ) : ZMod 2)
        rw [mul_zero, Int.cast_mul]
        change (0 : ZMod 2) = 0 * _
        rw [zero_mul]
      · simp [v₀, add_comm]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨d.orbitOpp (ZMod 2) (fun i => (sc.omega 0 i : ZMod 2)), ⟨_, rfl⟩, ?_⟩
      change e (d.orbitOpp (ZMod 2) (fun i => (sc.omega 0 i : ZMod 2))) = v₀
      rw [d.orbitOpp_cast (ZMod 2), he_cast, map_sub, sc.w₀_omega red 0]
      have hopp0 : (typeA 3).opp 0 = 2 := by decide
      rw [hopp0, map_neg, sub_neg_eq_add, sc.weightEquiv_omega, sc.weightEquiv_omega]
      funext j; fin_cases j <;> decide
  have ht0 : d.t₀ = 1 := by
    rw [Flag.Data.t₀, ← e.finrank_map_eq, hrange, finrank_span_singleton hv₀_ne]
  have hf : d.f = 1 := by
    rw [Flag.Data.f, hr, ht0]
  exact ⟨hN, hr, hD, ht0, hf⟩

end GeneralLatticeInvariants

section SL4Invariants
variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

theorem SL4.stdData_invariants :
    (SL4.stdData K).N = 6 ∧ (SL4.stdData K).r = 2 ∧ (SL4.stdData K).D = 8 ∧
    (SL4.stdData K).t₀ = 1 ∧ (SL4.stdData K).f = 1 :=
  typeA3_sc_invariants (SL4.reductive K) (SL4.stdData_hasType K) (SL4.stdData_simplyConnected K)

theorem SL4.stdData_N : (SL4.stdData K).N = 6 := (SL4.stdData_invariants K).1
theorem SL4.stdData_r : (SL4.stdData K).r = 2 := (SL4.stdData_invariants K).2.1
theorem SL4.stdData_D : (SL4.stdData K).D = 8 := (SL4.stdData_invariants K).2.2.1
theorem SL4.stdData_t₀ : (SL4.stdData K).t₀ = 1 := (SL4.stdData_invariants K).2.2.2.1
theorem SL4.stdData_f : (SL4.stdData K).f = 1 := (SL4.stdData_invariants K).2.2.2.2

end SL4Invariants
end
end CharTwo.G2SL4

