import CharTwo.ExampleSp4Cotangent

/-!
# The Lie algebra `sp₄`, symmetric coordinates `Z = z J`, differential, and restricted square

Using `generic * generic⁻¹ = 1` in `Coord K`, write `generic = 1 + M` and
`generic⁻¹ = 1 + M'` with entries in the augmentation ideal `m`. In
characteristic two, `(M + M') - M² = M * (M + M')` has entries in `m³`, giving
`d(z_{ij}) = (z²)_{ij}` and in symmetric coordinates `Z = z J`:
`d(Z_{ij}) = (Z J Z)_{ij}`, with `d(Z_{ii}) = 0`. We also identify
`Lie(Sp₄) ≃ₗ[K] sp₄(K) ≃ₗ[K] Sym₄(K)` (dimension `10`), prove `rsq` is matrix
squaring (`Z ↦ Z J Z`), and establish the adjoint action formulas.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open AffineGroup MvPolynomial Symbol
open scoped TensorProduct

variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] coord_char

def δ (i j : Fin 4) : Coord K :=
  entry K i j - (1 : Matrix (Fin 4) (Fin 4) (Coord K)) i j

omit [CharP K 2] in
theorem δ_mem (i j : Fin 4) : δ K i j ∈ (group K).m := by
  rw [δ, AffineGroup.mem_m, map_sub, counit]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

omit [CharP K 2] in
theorem σ_δ_mem (i j : Fin 4) : (group K).σ (δ K i j) ∈ (group K).m := by
  rw [AffineGroup.mem_m, AffineGroup.counit_inv]
  exact ((group K).mem_m _).mp (δ_mem K i j)

omit [CharP K 2] in
theorem entry_eq_one_add_δ (i j : Fin 4) :
    entry K i j = (1 : Matrix (Fin 4) (Fin 4) (Coord K)) i j + δ K i j := by
  rw [δ, add_sub_cancel]

omit [CharP K 2] in
theorem σ_entry_eq_one_add_σ_δ (i j : Fin 4) :
    (group K).σ (entry K i j) =
      (1 : Matrix (Fin 4) (Fin 4) (Coord K)) i j + (group K).σ (δ K i j) := by
  have h := congrArg (group K).σ (entry_eq_one_add_δ K i j)
  rw [map_add] at h
  refine h.trans ?_
  congr 1
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private theorem δ_transfer_eq (i j : Fin 4) :
    δ K i j + (group K).σ (δ K i j) =
      ∑ k : Fin 4, δ K i k * (group K).σ (δ K k j) := by
  let M : Matrix (Fin 4) (Fin 4) (Coord K) := Matrix.of (δ K)
  let M' : Matrix (Fin 4) (Fin 4) (Coord K) := Matrix.of fun a b => (group K).σ (δ K a b)
  have h1 : (generic K).val = 1 + M := by
    ext a b; exact entry_eq_one_add_δ K a b
  have h2 : (generic K)⁻¹.val = 1 + M' := by
    ext a b
    exact (inverse K a b).symm.trans (σ_entry_eq_one_add_σ_δ K a b)
  have hmul : (1 + M) * (1 + M') = (1 : Matrix (Fin 4) (Fin 4) (Coord K)) := by
    rw [← h1, ← h2]
    exact congrArg Subtype.val (mul_inv_cancel (generic K))
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, add_assoc] at hmul
  have hz : M + M' + M * M' = 0 := by
    have h0 := congrArg (fun X => X - 1) hmul
    simp only [add_sub_cancel_left, sub_self] at h0
    rw [← add_assoc, add_comm M' M] at h0
    exact h0
  have heq := congrFun (congrFun hz i) j
  simp only [Matrix.add_apply, Matrix.zero_apply] at heq
  have hsub : (M + M') i j - (M * M') i j = 0 := by
    rw [CharTwo.sub_eq_add]
    exact heq
  exact sub_eq_zero.mp hsub

theorem δ_transfer_mem_sq (i j : Fin 4) :
    δ K i j + (group K).σ (δ K i j) ∈ (group K).m ^ 2 := by
  rw [δ_transfer_eq]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [pow_two]
  exact Ideal.mul_mem_mul (δ_mem K i k) (σ_δ_mem K k j)

theorem δ_transfer_mod_cube (i j : Fin 4) :
    (δ K i j + (group K).σ (δ K i j)) - ∑ k : Fin 4, δ K i k * δ K k j ∈ (group K).m ^ 3 := by
  have hcalc :
      (δ K i j + (group K).σ (δ K i j)) - ∑ k : Fin 4, δ K i k * δ K k j =
        ∑ k : Fin 4, δ K i k * (δ K k j + (group K).σ (δ K k j)) := by
    rw [δ_transfer_eq, CharTwo.sub_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, add_comm]
  rw [hcalc]
  refine Ideal.sum_mem _ fun k _ => ?_
  have h1 : δ K i k ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i k
  exact mul_pow_mem h1 (δ_transfer_mem_sq K k j)

abbrev init {n : ℕ} (x : Coord K) (hx : x ∈ (group K).m ^ n) :=
  (group K).initial (reductive K).smooth x hx

theorem δ_initial (i j : Fin 4) (h : δ K i j ∈ (group K).m ^ 1) :
    init K (δ K i j) h = zJet K i j := by
  rw [init, jet_initial, δ, map_sub]
  by_cases hij : i = j
  · subst hij; simp [AffineGroup.linearJet_one]
  · simp [hij]

theorem d_zJet (i j : Fin 4) :
    (group K).polyD.d (zJet K i j) = ∑ k : Fin 4, zJet K i k * zJet K k j := by
  have h1 : δ K i j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i j
  have hsq : ∑ k : Fin 4, δ K i k * δ K k j ∈ (group K).m ^ 2 := by
    refine Ideal.sum_mem _ fun k _ => ?_
    have ha : δ K i k ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i k
    have hb : δ K k j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K k j
    exact mul_pow_mem ha hb
  rw [← δ_initial K i j h1, (group K).inversion_d (reductive K).smooth h1]
  have hmod :
      init K (δ K i j + (group K).σ (δ K i j)) ((group K).inversion_raises h1) =
        init K (∑ k : Fin 4, δ K i k * δ K k j) hsq :=
    congrArg ((group K).adicIso (reductive K).smooth)
      ((term_eq_iff (adic (group K).m) _ hsq).mpr (δ_transfer_mod_cube K i j))
  refine hmod.trans ?_
  have hsum : ∀ (S : Finset (Fin 4)) (hS : ∑ k ∈ S, δ K i k * δ K k j ∈ (group K).m ^ 2),
      init K (∑ k ∈ S, δ K i k * δ K k j) hS = ∑ k ∈ S, zJet K i k * zJet K k j := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      intro hS
      change (group K).initial (reductive K).smooth 0 hS = 0
      exact (group K).initial_zero_iff (reductive K).smooth hS |>.mpr (zero_mem _)
    | insert a s ha ih =>
      intro hS
      have hterm : δ K i a * δ K a j ∈ (group K).m ^ 2 := by
        have h1a : δ K i a ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i a
        have h1b : δ K a j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K a j
        exact mul_pow_mem h1a h1b
      have hrest : ∑ k ∈ s, δ K i k * δ K k j ∈ (group K).m ^ 2 := by
        refine Ideal.sum_mem _ fun k _ => ?_
        have h1a : δ K i k ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i k
        have h1b : δ K k j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K k j
        exact mul_pow_mem h1a h1b
      have heq : ∑ k ∈ insert a s, δ K i k * δ K k j =
          δ K i a * δ K a j + ∑ k ∈ s, δ K i k * δ K k j := Finset.sum_insert ha
      have hadd :
          init K (∑ k ∈ insert a s, δ K i k * δ K k j) hS =
            init K (δ K i a * δ K a j) hterm + init K (∑ k ∈ s, δ K i k * δ K k j) hrest := by
        have hcong : init K (∑ k ∈ insert a s, δ K i k * δ K k j) hS =
            init K (δ K i a * δ K a j + ∑ k ∈ s, δ K i k * δ K k j) (add_mem hterm hrest) :=
          congrArg ((group K).adicIso (reductive K).smooth) (term_congr _ heq)
        exact hcong.trans ((congrArg ((group K).adicIso (reductive K).smooth)
          (term_add (adic (group K).m) hterm hrest).symm).trans (map_add _ _ _))
      rw [hadd, Finset.sum_insert ha, ih hrest]
      congr 1
      have h1a : δ K i a ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i a
      have h1b : δ K a j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K a j
      exact ((group K).initial_mul (reductive K).smooth h1a h1b).trans
        (congrArg₂ (· * ·) (δ_initial K i a h1a) (δ_initial K a j h1b))
  exact hsum Finset.univ hsq

theorem d_Z (i j : Fin 4) :
    (group K).polyD.d (Z K i j) = ∑ k : Fin 4, Z K i k * Z K (swap k) j := by
  rw [Z, d_zJet, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Z, swap]
  abel

theorem d_Z_diag (i : Fin 4) : (group K).polyD.d (Z K i i) = 0 := by
  rw [d_Z, Fin.sum_univ_four]
  simp only [swap, Z_symm K 0 i, Z_symm K 1 i, Z_symm K 2 i, Z_symm K 3 i]
  rw [mul_comm (Z K i 1) (Z K i 0), mul_comm (Z K i 3) (Z K i 2)]
  rw [add_self_alg K (Z K i 0 * Z K i 1), zero_add, add_self_alg K (Z K i 2 * Z K i 3)]

/-- The Lie algebra `sp₄(K)` of `4 × 4` symplectic matrices `Mᵀ J + J M = 0`. -/
def sp4 : Submodule K (Matrix (Fin 4) (Fin 4) K) where
  carrier := {M | M.transpose * J K + J K * M = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B).transpose * J K + J K * (A + B) = 0
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc
      A.transpose * J K + B.transpose * J K + (J K * A + J K * B)
          = (A.transpose * J K + J K * A) + (B.transpose * J K + J K * B) := by abel
      _ = 0 := by rw [hA, hB, add_zero]
  smul_mem' c A hA := by
    change (c • A).transpose * J K + J K * (c • A) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero]

/-- The 10-dimensional space `Sym₄(K)` of symmetric `4 × 4` matrices. -/
def sym4 : Submodule K (Matrix (Fin 4) (Fin 4) K) where
  carrier := {Z | Z.transpose = Z}
  zero_mem' := Matrix.transpose_zero
  add_mem' {A B} hA hB := by
    change (A + B).transpose = A + B
    rw [Matrix.transpose_add, hA, hB]
  smul_mem' c A hA := by
    change (c • A).transpose = c • A
    rw [Matrix.transpose_smul, hA]

theorem at_jet (x : (group K).lie) (f : Coord K) :
    (group K).model.atVector x ((group K).linearJet f) = x.val.lin f :=
  (group K).model.atVector_linear _ _

def lieMap : (group K).lie →ₗ[K] sp4 K where
  toFun x := ⟨Matrix.of fun i j => x.val.lin (entry K i j),
    (sympLie_iff_mul_J_symm _).mpr (by
      ext i j
      rw [Matrix.transpose_apply, mul_J_apply_alg K, mul_J_apply_alg K]
      change x.val.lin (entry K j (swap i)) = x.val.lin (entry K i (swap j))
      rw [← at_jet, ← at_jet]
      exact congrArg ((group K).model.atVector x) (Z_symm K j i))⟩
  map_add' _ _ := Subtype.ext (Matrix.ext fun _ _ => rfl)
  map_smul' _ _ := Subtype.ext (Matrix.ext fun _ _ => rfl)

theorem lieMap_tangent (x : (group K).lie) :
    (lieMap K x).val = (tangent K K ((group K).model.atVector x)).val := by
  ext i j
  exact (at_jet K x (entry K i j)).symm

theorem lieMap_injective : Function.Injective (lieMap K) := by
  intro x y h
  have ht : tangent K K ((group K).model.atVector x) =
      tangent K K ((group K).model.atVector y) :=
    Subtype.ext ((lieMap_tangent K x).symm.trans ((congrArg Subtype.val h).trans (lieMap_tangent K y)))
  have he := (tangent K K).injective ht
  apply Subtype.ext
  apply Dual.ext
  intro z
  rw [← at_jet, ← at_jet, he]

theorem lieMap_surjective : Function.Surjective (lieMap K) := by
  intro M
  let p := atMatrix K M.val M.prop
  let x : (group K).lie := ⟨Dual.ofLin (group K) ((group K).vector p),
    (group K).vector_derives p⟩
  refine ⟨x, Subtype.ext (Matrix.ext fun i j => ?_)⟩
  exact atMatrix_zJet K M.val M.prop i j

def lieEquiv : (group K).lie ≃ₗ[K] sp4 K :=
  LinearEquiv.ofBijective (lieMap K) ⟨lieMap_injective K, lieMap_surjective K⟩

theorem lieEquiv_apply (x : (group K).lie) (i j : Fin 4) :
    (lieEquiv K x).val i j = x.val.lin (entry K i j) := rfl

/-- Identification `sp₄(K) ≃ₗ[K] Sym₄(K)` via `z ↦ Z = z J`. -/
def sp4ToSym4 : sp4 K ≃ₗ[K] sym4 K where
  toFun M := ⟨M.val * J K, (sympLie_iff_mul_J_symm M.val).mp M.prop⟩
  invFun Z := ⟨Z.val * J K, (sympLie_iff_mul_J_symm (Z.val * J K)).mpr (by
    rw [Matrix.mul_assoc, J_mul_J_charTwo, Matrix.mul_one]; exact Z.prop)⟩
  left_inv M := Subtype.ext (by dsimp only; rw [Matrix.mul_assoc, J_mul_J_charTwo, Matrix.mul_one])
  right_inv Z := Subtype.ext (by dsimp only; rw [Matrix.mul_assoc, J_mul_J_charTwo, Matrix.mul_one])
  map_add' _ _ := Subtype.ext (Matrix.add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.smul_mul _ _ _)

/-- Identification `Lie(Sp₄) ≃ₗ[K] Sym₄(K)` sending `z` to `Z = z J`. -/
def lieSymEquiv : (group K).lie ≃ₗ[K] sym4 K :=
  (lieEquiv K).trans (sp4ToSym4 K)

theorem lieSymEquiv_apply (x : (group K).lie) (i j : Fin 4) :
    (lieSymEquiv K x).val i j = (group K).model.atVector x (Z K i j) := by
  change ((lieEquiv K x).val * J K) i j = _
  rw [mul_J_apply_alg K, lieEquiv_apply, ← at_jet]

theorem lie_dimension : Module.finrank K (group K).lie = 10 := by
  rw [(lieSymEquiv K).finrank_eq]
  let e : sym4 K ≃ₗ[K] (SymIdx → K) :=
    { toFun := fun Z t => Z.val t.val.1 t.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨Matrix.of fun i j => y (symIdx i j), by
        ext i j; simp [symIdx_comm]⟩
      left_inv := fun Z => Subtype.ext (Matrix.ext fun i j => by
        change Z.val (symIdx i j).val.1 (symIdx i j).val.2 = Z.val i j
        unfold symIdx
        split_ifs with h
        · rfl
        · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M i j) Z.prop)
      right_inv := fun y => funext fun t => by
        change y (symIdx t.val.1 t.val.2) = y t
        rw [symIdx_of_le t.prop] }
  rw [e.finrank_eq, Module.finrank_pi]
  decide

theorem lie_rsq (x : (group K).lie) :
    (lieEquiv K ((group K).rsq x)).val = (lieEquiv K x).val * (lieEquiv K x).val := by
  ext i j
  have hv := ((group K).polynomial_d ((group K).jetCovector (entry K i j)) x).symm
  change (lieEquiv K ((group K).rsq x)).val i j =
    (group K).model.atVector x ((group K).polyD.d (zJet K i j)) at hv
  rw [hv, d_zJet, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, at_jet, at_jet]
  rfl

theorem lieSym_rsq (x : (group K).lie) :
    (lieSymEquiv K ((group K).rsq x)).val =
      (lieSymEquiv K x).val * J K * (lieSymEquiv K x).val := by
  change (lieEquiv K ((group K).rsq x)).val * J K =
    ((lieEquiv K x).val * J K) * J K * ((lieEquiv K x).val * J K)
  rw [lie_rsq, Matrix.mul_assoc ((lieEquiv K x).val) (J K) (J K), J_mul_J_charTwo,
    Matrix.mul_one, Matrix.mul_assoc]

omit [CharP K 2] in
theorem conjugate_pull_entry (g : (group K).Point K) (i j : Fin 4) :
    (conjugate g).pull (entry K i j) =
      ∑ r : Fin 4, ∑ s : Fin 4,
        ((points K K g⁻¹).val i r * (points K K g).val s j) • entry K r s := by
  change ((base (Coord K) g)⁻¹ * (group K).generic * base (Coord K) g).eval (entry K i j) = _
  rw [← base_inv, ← points_entry, map_mul, map_mul]
  have hb (h : (group K).Point K) (a b : Fin 4) :
      (points K (Coord K) (base (Coord K) h)).val a b =
        algebraMap K (Coord K) ((points K K h).val a b) := rfl
  have hg : points K (Coord K) (group K).generic = generic K := Mat.ext fun _ _ => rfl
  rw [hg]
  change (((points K (Coord K) (base (Coord K) g⁻¹)).val * (generic K).val) *
    (points K (Coord K) (base (Coord K) g)).val) i j = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hb, hb, generic_entry, Algebra.smul_def (R := K) (A := Coord K), map_mul]
  ring

theorem lie_conj (g : (group K).Point K) (x : (group K).lie) :
    (lieEquiv K ((conjugate g).tangent x)).val =
      (points K K g⁻¹).val * (lieEquiv K x).val * (points K K g).val := by
  ext i j
  change x.val.lin ((conjugate g).pull (entry K i j)) = _
  rw [conjugate_pull_entry, map_sum]
  change ∑ r : Fin 4, x.val.lin (∑ s : Fin 4, _) =
    ∑ s : Fin 4, (∑ r : Fin 4, (points K K g⁻¹).val i r * (lieEquiv K x).val r s) *
      (points K K g).val s j
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  rw [lieEquiv_apply]
  ring

theorem lie_conj_inv (g : (group K).Point K) (x : (group K).lie) :
    (lieEquiv K ((conjugate g⁻¹).tangent x)).val =
      (points K K g).val * (lieEquiv K x).val * (points K K g⁻¹).val := by
  rw [lie_conj, inv_inv]

theorem lieSym_conj_inv (g : (group K).Point K) (x : (group K).lie) :
    (lieSymEquiv K ((conjugate g⁻¹).tangent x)).val =
      (points K K g).val * (lieSymEquiv K x).val * (points K K g).val.transpose := by
  change (lieEquiv K ((conjugate g⁻¹).tangent x)).val * J K =
    (points K K g).val * ((lieEquiv K x).val * J K) * (points K K g).val.transpose
  rw [lie_conj_inv, map_inv, Mat.coe_inv_charTwo]
  simp only [Matrix.mul_assoc, J_mul_J_charTwo, Matrix.mul_one]

theorem adj_entry {R : Type} [CommRing R] [Algebra K R]
    (g : (group K).Point R) (p : (group K).Q →ₐ[K] R) (i j : Fin 4) :
    (group K).adj g ((group K).vector p) (entry K i j) =
      ((points K R g⁻¹).val * (tangent K R p).val * (points K R g).val) i j := by
  have hconv (u w : Coord K →ₗ[K] R) (a b : Fin 4) :
      (group K).conv u w (entry K a b) = ∑ k : Fin 4, u (entry K a k) * w (entry K k b) := by
    have hΔ : (group K).Δ (entry K a b) = ∑ k : Fin 4, entry K a k ⊗ₜ[K] entry K k b := by
      let q₁ : (group K).Point (Coord K ⊗[K] Coord K) := ⟨Algebra.TensorProduct.includeLeft⟩
      let q₂ : (group K).Point (Coord K ⊗[K] Coord K) := ⟨Algebra.TensorProduct.includeRight⟩
      have hm : (q₁ * q₂).eval (entry K a b) = (group K).Δ (entry K a b) := by
        rw [Point.mul_eval]
        generalize (group K).Δ (entry K a b) = t
        induction t using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add, hx, hy]
        | tmul x y =>
          rw [Algebra.TensorProduct.productMap_apply_tmul]
          change (x ⊗ₜ[K] (1 : Coord K)) * ((1 : Coord K) ⊗ₜ[K] y) = x ⊗ₜ[K] y
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [← hm, ← points_entry, map_mul]
      change ((points K _ q₁).val * (points K _ q₂).val) a b = _
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (entry K a k ⊗ₜ[K] (1 : Coord K)) * ((1 : Coord K) ⊗ₜ[K] entry K k b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [AffineGroup.conv_apply, hΔ, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pair_tmul]
  rw [AffineGroup.adj, hconv]
  simp only [hconv, AlgHom.toLinearMap_apply, ← points_entry, tangent_entries]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_apply]

end
end CharTwo.Sp4
