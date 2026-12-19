import CharTwo.ExampleG2SL4SL4Torus

/-!
# The standard flag of `SL₄`

Over an infinite field of characteristic two, every matrix in `SL₄(K)` reduces by
left and right multiplication by upper-triangular matrices to a permutation matrix
`permMat K σ`. Any non-identity permutation has an inversion `i < j` with `σ j < σ i`,
so conjugating the upper root subgroup `T_{σ j, σ i}(K)` produces `T_{j, i}(K)`
opposite to `T_{i, j}(K)`. Since `SL₂(K)` is perfect, no subgroup strictly containing
the upper-triangular subgroup `B` is solvable. Conjugating by the anti-diagonal
permutation matrix `w0Mat` gives the opposite lower-triangular Borel `B⁻` and
`stdFlag : (group K).Flag`.
-/
namespace CharTwo.G2SL4.SL4
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice
open scoped commutatorElement

variable (K : Type) [Field K] [CharP K 2]

def transvecPt {i j : Fin 4} (hij : i ≠ j) (c : K) : (group K).Point K :=
  (points K K).symm (transvec hij c)

omit [CharP K 2] in
theorem points_transvecPt {i j : Fin 4} (hij : i ≠ j) (c : K) :
    points K K (transvecPt K hij c) = transvec hij c :=
  MulEquiv.apply_symm_apply _ _

omit [CharP K 2] in
theorem upper_transvec {i j : Fin 4} (hlt : i < j) (c : K) :
    transvecPt K (ne_of_lt hlt) c ∈ upperSubgroup K := by
  intro u v hvu
  rw [points_transvecPt, transvec_apply]
  have h1 : u ≠ v := ne_of_gt hvu
  have h2 : ¬ (i = u ∧ j = v) := fun ⟨hi, hj⟩ => by subst hi hj; exact lt_asymm hlt hvu
  simp [h1, h2]

/-! ### Permutation matrices in characteristic two -/

private theorem zunits_smul_charTwo (u : ℤˣ) (x : K) : u • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_smul ℤˣ x
  · rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, CharTwo.neg_eq]

def permMat (σ : Equiv.Perm (Fin 4)) : Mat K :=
  .mk (Matrix.of fun i j => if j = σ i then (1 : K) else 0) (by
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single σ⁻¹]
    · rw [zunits_smul_charTwo]
      refine Finset.prod_eq_one fun i _ => ?_
      simp
    · intro τ _ hτ
      have hex : ∃ i : Fin 4, i ≠ σ (τ i) := by
        by_contra h
        push Not at h
        apply hτ
        exact Equiv.Perm.ext fun i => σ.injective ((h i).symm.trans (σ.apply_symm_apply i).symm)
      obtain ⟨i, hi⟩ := hex
      have hp0 : ∏ j : Fin 4, (if j = σ (τ j) then (1 : K) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      change Equiv.Perm.sign τ • (∏ j : Fin 4, (if j = σ (τ j) then (1 : K) else 0)) = 0
      rw [hp0, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h)

theorem permMat_apply (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    permMat K σ i j = if j = σ i then 1 else 0 := rfl

theorem permMat_one : permMat K 1 = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [permMat_apply]
  change (if j = i then (1 : K) else 0) = (1 : Matrix (Fin 4) (Fin 4) K) i j
  simp [Matrix.one_apply, eq_comm]

theorem permMat_inv (σ : Equiv.Perm (Fin 4)) : (permMat K σ)⁻¹ = permMat K σ⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change ∑ k : Fin 4, permMat K σ i k * permMat K σ⁻¹ k j = (1 : Matrix (Fin 4) (Fin 4) K) i j
  rw [Finset.sum_eq_single (σ i)]
  · simp [permMat_apply, Matrix.one_apply, eq_comm]
  · intro k _ hk; simp [permMat_apply, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMat_conj_transvec (σ : Equiv.Perm (Fin 4)) {i j : Fin 4} (hij : i ≠ j) (x : K) :
    permMat K σ * transvec hij x * (permMat K σ)⁻¹ =
      transvec (σ.symm.injective.ne hij) x := by
  rw [permMat_inv]
  apply Matrix.SpecialLinearGroup.ext
  intro u v
  change ∑ r : Fin 4, (∑ k : Fin 4, permMat K σ u k * transvec hij x k r) *
      permMat K σ⁻¹ r v = transvec (σ.symm.injective.ne hij) x u v
  rw [Finset.sum_eq_single (σ v)]
  · rw [Finset.sum_eq_single (σ u)]
    · simp only [permMat_apply, ite_true, one_mul, transvec_apply]
      have h1 : (σ u = σ v) ↔ (u = v) := σ.injective.eq_iff
      have h2 : (i = σ u ∧ j = σ v) ↔ (σ.symm i = u ∧ σ.symm j = v) := by
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, Equiv.symm_apply_apply], by rw [h2, Equiv.symm_apply_apply]⟩
        · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1, Equiv.apply_symm_apply], by rw [← h2, Equiv.apply_symm_apply]⟩
      simp [h1, h2]
    · intro k _ hk; simp [permMat_apply, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    have hne : v ≠ σ⁻¹ r := fun h => hr (by rw [h]; exact (σ.apply_symm_apply r).symm)
    rw [permMat_apply, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

def permPt (σ : Equiv.Perm (Fin 4)) : (group K).Point K :=
  (points K K).symm (permMat K σ)

def w0Perm : Equiv.Perm (Fin 4) where
  toFun i := ⟨3 - i.val, by omega⟩
  invFun i := ⟨3 - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

def w0Mat : Mat K := permMat K w0Perm
def w0Pt : (group K).Point K := permPt K w0Perm

theorem w0Perm_inv : w0Perm⁻¹ = w0Perm := by
  ext i; rfl

theorem w0Mat_inv : (w0Mat K)⁻¹ = w0Mat K := by
  rw [w0Mat, permMat_inv, w0Perm_inv]

/-! ### Non-solvability from opposite root subgroups -/

omit [CharP K 2] in
private theorem transvec_add {i j : Fin 4} (hij : i ≠ j) (a b : K) :
    transvec hij a * transvec hij b = transvec hij (a + b) := by
  apply Matrix.SpecialLinearGroup.ext
  intro u v
  change (((1 : Matrix (Fin 4) (Fin 4) K) + Matrix.single i j a) *
      ((1 : Matrix (Fin 4) (Fin 4) K) + Matrix.single i j b)) u v =
    ((1 : Matrix (Fin 4) (Fin 4) K) + Matrix.single i j (a + b)) u v
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    single_mul_single, ite_eq_right hij.symm, add_zero, add_assoc]
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

private def weylPair {i j : Fin 4} (hij : i ≠ j) (u : K) : (group K).Point K :=
  transvecPt K hij u * transvecPt K hij.symm u⁻¹ * transvecPt K hij u

private def diagPairPt {i j : Fin 4} (hij : i ≠ j) (u : K) : (group K).Point K :=
  weylPair K hij u * weylPair K hij 1

private theorem weylPair_apply {i j : Fin 4} (hij : i ≠ j) {c : K} (hc : c ≠ 0) (r s : Fin 4) :
    points K K (weylPair K hij c) r s =
      if r = i ∧ s = j then c else if r = j ∧ s = i then c⁻¹ else
      if r = s ∧ r ≠ i ∧ r ≠ j then 1 else 0 := by
  have ht (x y : Fin 4) (hxy : x ≠ y) (z : K) :
      (points K K (transvecPt K hxy z)).val =
        (1 : Matrix (Fin 4) (Fin 4) K) + Matrix.single x y z := by
    rw [points_transvecPt]; rfl
  have hval : (points K K (weylPair K hij c)).val =
      (1 : Matrix (Fin 4) (Fin 4) K) + Matrix.single i j c + Matrix.single j i c⁻¹ +
        Matrix.single i i 1 + Matrix.single j j 1 := by
    simp only [weylPair, map_mul, Matrix.SpecialLinearGroup.coe_mul, ht, add_mul, mul_add,
      one_mul, mul_one, single_mul_single, ite_true, hij.symm, ite_false, add_zero]
    rw [mul_inv_cancel₀ hc, inv_mul_cancel₀ hc, one_mul]
    ext x y
    simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases hxi : x = i
    · subst hxi
      by_cases hyi : y = x
      · subst hyi; simp [hij.symm, CharTwo.add_self_eq_zero]
      · by_cases hyj : y = j
        · subst hyj; simp [hij, hij.symm, CharTwo.add_self_eq_zero]
        · simp [Ne.symm hyi, Ne.symm hyj]
    · by_cases hxj : x = j
      · subst hxj
        by_cases hyj : y = x
        · subst hyj; simp [hij, CharTwo.add_self_eq_zero]
        · by_cases hyi : y = i
          · subst hyi; simp [hij, hij.symm]
          · simp [Ne.symm hyi, Ne.symm hyj]
      · by_cases hxy : x = y
        · subst hxy; simp [Ne.symm hxi, Ne.symm hxj]
        · simp [hxy, Ne.symm hxi, Ne.symm hxj]
  change (points K K (weylPair K hij c)).val r s = _
  rw [hval]
  simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hri : r = i
  · subst hri
    by_cases hsj : s = j
    · subst hsj; simp [hij, hij.symm]
    · by_cases hsi : s = r
      · subst hsi; simp [hij, hij.symm, CharTwo.add_self_eq_zero]
      · simp [hij, hsj, Ne.symm hsi, Ne.symm hsj]
  · by_cases hrj : r = j
    · subst hrj
      by_cases hsi : s = i
      · subst hsi; simp [hij, hij.symm]
      · by_cases hsj : s = r
        · subst hsj; simp [hij, hij.symm, CharTwo.add_self_eq_zero]
        · simp [hij.symm, hsi, Ne.symm hsi, Ne.symm hsj]
    · by_cases hrs : r = s
      · subst hrs; simp [hri, hrj, Ne.symm hri, Ne.symm hrj]
      · simp [hrs, hri, hrj, Ne.symm hri, Ne.symm hrj]

private theorem diagPairPt_apply {i j : Fin 4} (hij : i ≠ j) {u : K} (hu : u ≠ 0) (a b : Fin 4) :
    points K K (diagPairPt K hij u) a b =
      if a = b then (if a = i then u else if a = j then u⁻¹ else 1) else 0 := by
  rw [diagPairPt, map_mul]
  change ∑ k : Fin 4, points K K (weylPair K hij u) a k * points K K (weylPair K hij 1) k b = _
  by_cases hai : a = i
  · subst hai
    rw [Finset.sum_eq_single j]
    · rw [weylPair_apply K hij hu, weylPair_apply K hij one_ne_zero]
      by_cases hbi : b = a
      · subst hbi; simp [hij.symm]
      · simp [hij.symm, hbi, Ne.symm hbi]
    · intro k _ hkj; rw [weylPair_apply K hij hu]; simp [hkj, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · by_cases haj : a = j
    · subst haj
      rw [Finset.sum_eq_single i]
      · rw [weylPair_apply K hij hu, weylPair_apply K hij one_ne_zero]
        by_cases hbj : b = a
        · subst hbj; simp [hij, hij.symm]
        · simp [hij, hbj, Ne.symm hbj]
      · intro k _ hki; rw [weylPair_apply K hij hu]; simp [hki, hij.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.sum_eq_single a]
      · rw [weylPair_apply K hij hu, weylPair_apply K hij one_ne_zero]
        by_cases hab : a = b
        · subst hab; simp [hai, haj]
        · simp [hai, haj, hab]
      · intro k _ hka; rw [weylPair_apply K hij hu]; simp [hai, haj, Ne.symm hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha

private theorem diagPairPt_comm {i j : Fin 4} (hij : i ≠ j) {u : K} (hu : u ≠ 0) (x : K) :
    ⁅diagPairPt K hij u, transvecPt K hij x⁆ = transvecPt K hij ((u ^ 2 + 1) * x) := by
  apply (points K K).injective
  have hinv : (diagPairPt K hij u)⁻¹ = diagPairPt K hij u⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    apply (points K K).injective
    apply Matrix.SpecialLinearGroup.ext
    intro a b
    rw [map_mul, map_one]
    change ∑ k : Fin 4, points K K (diagPairPt K hij u) a k *
      points K K (diagPairPt K hij u⁻¹) k b = (1 : Matrix (Fin 4) (Fin 4) K) a b
    rw [Finset.sum_eq_single a]
    · rw [diagPairPt_apply K hij hu, diagPairPt_apply K hij (inv_ne_zero hu)]
      by_cases hab : a = b
      · subst hab
        by_cases hai : a = i
        · subst hai; simp [mul_inv_cancel₀ hu]
        · by_cases haj : a = j
          · subst haj; simp [hai, inv_mul_cancel₀ hu]
          · simp [hai, haj]
      · simp [hab]
    · intro k _ hka
      rw [diagPairPt_apply K hij hu, ite_eq_right (Ne.symm hka), zero_mul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [commutatorElement_def, map_mul, map_mul, map_mul, hinv, map_inv, points_transvecPt,
    transvec_inv_charTwo hij x]
  have hconj :
      points K K (diagPairPt K hij u) * transvec hij x * points K K (diagPairPt K hij u⁻¹) =
        transvec hij (u ^ 2 * x) := by
    apply Matrix.SpecialLinearGroup.ext
    intro a b
    change ∑ r : Fin 4, (∑ k : Fin 4, points K K (diagPairPt K hij u) a k * transvec hij x k r) *
      points K K (diagPairPt K hij u⁻¹) r b = transvec hij (u ^ 2 * x) a b
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · rw [diagPairPt_apply K hij hu, diagPairPt_apply K hij (inv_ne_zero hu),
          transvec_apply, transvec_apply]
        by_cases hab : a = b
        · subst hab
          by_cases hai : a = i
          · subst hai; simp [hij.symm, mul_inv_cancel₀ hu]
          · by_cases haj : a = j
            · subst haj; simp [hai, hij, inv_mul_cancel₀ hu]
            · simp [hai, haj, Ne.symm hai]
        · by_cases hpair : i = a ∧ j = b
          · rcases hpair with ⟨rfl, rfl⟩
            simp [hij, hij.symm, pow_two]; ring
          · simp [hab, hpair]
      · intro k _ hka
        rw [diagPairPt_apply K hij hu, ite_eq_right (Ne.symm hka), zero_mul]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro r _ hrb
      rw [diagPairPt_apply K hij (inv_ne_zero hu), ite_eq_right hrb, mul_zero]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [hconj, transvec_add, points_transvecPt, show u ^ 2 * x + x = (u ^ 2 + 1) * x by ring]

private theorem not_solvable_of_pair [Infinite K] {C : Subgroup ((group K).Point K)}
    {i j : Fin 4} (hij : i ≠ j)
    (h1 : ∀ x : K, transvecPt K hij x ∈ C) (h2 : ∀ x : K, transvecPt K hij.symm x ∈ C) :
    ¬ Group.IsSolvable C := by
  obtain ⟨u, hu0, hu1⟩ : ∃ u : K, u ≠ 0 ∧ u ≠ 1 := by
    classical
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    exact ⟨u, fun h => hu (by simp [h]), fun h => hu (by simp [h])⟩
  have hu2 : u ^ 2 + 1 ≠ 0 := by
    intro h
    have hsq : (u + 1) ^ 2 = 0 := by rw [CharTwo.add_sq, one_pow]; exact h
    have h0 : u + 1 = 0 := eq_zero_of_pow_eq_zero hsq
    exact hu1 (sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact h0))
  have step : ∀ n : ℕ,
      (∀ x : K, (⟨transvecPt K hij x, h1 x⟩ : C) ∈ Subgroup.derivedSeries C n) ∧
      (∀ x : K, (⟨transvecPt K hij.symm x, h2 x⟩ : C) ∈ Subgroup.derivedSeries C n) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => trivial, fun _ => trivial⟩
    | succ n ih =>
      have mem_comm (a b : Fin 4) (hab : a ≠ b)
          (haC : ∀ x : K, transvecPt K hab x ∈ C)
          (hbC : ∀ x : K, transvecPt K hab.symm x ∈ C)
          (ha : ∀ x : K, (⟨transvecPt K hab x, haC x⟩ : C) ∈ Subgroup.derivedSeries C n)
          (hb : ∀ x : K, (⟨transvecPt K hab.symm x, hbC x⟩ : C) ∈ Subgroup.derivedSeries C n)
          (x : K) :
          (⟨transvecPt K hab x, haC x⟩ : C) ∈ Subgroup.derivedSeries C (n + 1) := by
        let H := Subgroup.derivedSeries C n
        let w1 : C := ⟨transvecPt K hab u, haC u⟩ * ⟨transvecPt K hab.symm u⁻¹, hbC u⁻¹⟩ *
          ⟨transvecPt K hab u, haC u⟩
        let w2 : C := ⟨transvecPt K hab 1, haC 1⟩ * ⟨transvecPt K hab.symm 1⁻¹, hbC 1⁻¹⟩ *
          ⟨transvecPt K hab 1, haC 1⟩
        have hw1 : w1 ∈ H := H.mul_mem (H.mul_mem (ha u) (hb u⁻¹)) (ha u)
        have hw2 : w2 ∈ H := H.mul_mem (H.mul_mem (ha 1) (hb 1⁻¹)) (ha 1)
        let d : C := w1 * w2
        have hd_mem : d ∈ H := H.mul_mem hw1 hw2
        have hd_val : d.val = diagPairPt K hab u := by
          simp only [d, w1, w2, diagPairPt, weylPair, Subgroup.coe_mul]
        let y := (u ^ 2 + 1)⁻¹ * x
        have hc : ⁅d, (⟨transvecPt K hab y, haC y⟩ : C)⁆ ∈
            Subgroup.derivedSeries C (n + 1) :=
          Subgroup.commutator_mem_commutator hd_mem (ha y)
        have heq : ⁅d, (⟨transvecPt K hab y, haC y⟩ : C)⁆ =
            (⟨transvecPt K hab x, haC x⟩ : C) := by
          apply Subtype.ext
          rw [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
            Subgroup.coe_inv, Subgroup.coe_inv, hd_val, ← commutatorElement_def,
            diagPairPt_comm K hab hu0 y]
          exact congrArg (transvecPt K hab) (by
            simp only [y, ← mul_assoc, mul_inv_cancel₀ hu2, one_mul])
        rwa [heq] at hc
      exact ⟨fun x => mem_comm i j hij h1 h2 ih.1 ih.2 x,
        fun x => mem_comm j i hij.symm h2 h1 ih.2 ih.1 x⟩
  intro hsolv
  obtain ⟨n, hn⟩ := hsolv
  have hmem := (step n).1 1
  rw [hn, Subgroup.mem_bot] at hmem
  have h1' : transvecPt K hij 1 = 1 := congrArg Subtype.val hmem
  have heq := congrArg (fun g : (group K).Point K => points K K g i j) h1'
  rw [points_transvecPt, transvec_apply, map_one] at heq
  simp [hij] at heq

/-! ### General Bruhat reduction `B M B ∋ permMat σ` for `SL₄` -/

private def Cleared (k : ℕ) (M : Mat K) : Prop :=
  ∀ r : Fin 4, 4 - k ≤ r.val →
    ∃ c : Fin 4, M r c ≠ 0 ∧ (∀ b : Fin 4, b ≠ c → M r b = 0) ∧ (∀ a : Fin 4, a ≠ r → M a c = 0)

private theorem bruhat_step (k : ℕ) (hk : k < 4) (M : Mat K) (hM : Cleared K k M) :
    ∃ (L R : Mat K), IsUpper K L ∧ IsUpper K R ∧ Cleared K (k + 1) (L * M * R) := by
  classical
  let r₀ : Fin 4 := ⟨3 - k, by omega⟩
  have hrow_ne : ∃ j : Fin 4, M r₀ j ≠ 0 := by
    by_contra h
    push Not at h
    have hdet0 : M.val.det = 0 := Matrix.det_eq_zero_of_row_eq_zero r₀ h
    exact one_ne_zero (M.prop.symm.trans hdet0)
  let S : Finset (Fin 4) := Finset.univ.filter fun j => M r₀ j ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hrow_ne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let c₀ : Fin 4 := S.min' hS
  have hc₀_mem : M r₀ c₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hc₀_min : ∀ b : Fin 4, b < c₀ → M r₀ b = 0 := by
    intro b hbc
    by_contra hne
    have hle : c₀ ≤ b := Finset.min'_le S b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    exact not_lt_of_ge hle hbc
  have hbelow : ∀ a : Fin 4, r₀ < a → M a c₀ = 0 := by
    intro a ha
    have ha' : 4 - k ≤ a.val := by
      have : r₀.val < a.val := ha
      change 3 - k < a.val at this
      omega
    obtain ⟨c, _, hrb, hac⟩ := hM a ha'
    have hcc0 : c ≠ c₀ := by
      intro heq; subst heq
      exact hc₀_mem (hac r₀ (ne_of_lt ha))
    exact hrb c₀ hcc0.symm
  -- Step 1: clear entries above `(r₀, c₀)` by left-multiplying by an upper unitriangular matrix `L`
  let Lmat : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of fun u v =>
      (if u = v then (1 : K) else 0) + (if u < r₀ ∧ v = r₀ then M u c₀ / M r₀ c₀ else 0)
  have hL_up : ∀ i j : Fin 4, j < i → Lmat i j = 0 := by
    intro i j hji
    have h1 : i ≠ j := ne_of_gt hji
    have h2 : ¬ (i < r₀ ∧ j = r₀) := fun ⟨h1', h2'⟩ => by subst h2'; exact lt_asymm hji h1'
    simp [Lmat, h1, h2]
  have hL_det : Lmat.det = 1 := by
    rw [det_of_upper _ hL_up]
    have hd (i : Fin 4) : Lmat i i = 1 := by
      have hne : ¬ (i < r₀ ∧ i = r₀) := fun ⟨h1, h2⟩ => lt_irrefl _ (h2 ▸ h1)
      simp [Lmat, hne]
    simp [hd]
  let L : Mat K := .mk Lmat hL_det
  let M₁ : Mat K := L * M
  have hM₁_apply (u v : Fin 4) :
      M₁ u v = M u v + if u < r₀ then (M u c₀ / M r₀ c₀) * M r₀ v else 0 := by
    change ∑ t : Fin 4, Lmat u t * M t v = _
    by_cases hu : u < r₀
    · have hne : u ≠ r₀ := ne_of_lt hu
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₀⟩)]
      have hrest : ∑ t ∈ (Finset.univ.erase u).erase r₀, Lmat u t * M t v = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht1 : t ≠ r₀ := (Finset.mem_erase.mp ht).1
        have ht2 : t ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        simp [Lmat, ht1, ht2.symm]
      rw [hrest, add_zero]
      have hLu : Lmat u u = 1 := by simp [Lmat, hne]
      have hLr : Lmat u r₀ = M u c₀ / M r₀ c₀ := by simp [Lmat, hne, hu]
      rw [hLu, hLr, one_mul, ite_eq_left hu]
    · rw [Finset.sum_eq_single u]
      · simp [Lmat, hu]
      · intro t _ htu; simp [Lmat, htu.symm, hu]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hM₁_ge (u v : Fin 4) (hu : ¬ u < r₀) : M₁ u v = M u v := by
    rw [hM₁_apply, ite_eq_right hu, add_zero]
  have hM₁_c₀ : ∀ a : Fin 4, a ≠ r₀ → M₁ a c₀ = 0 := by
    intro a ha
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · rw [hM₁_apply, ite_eq_left hlt, div_mul_cancel₀ _ hc₀_mem, CharTwo.add_self_eq_zero]
    · rw [hM₁_ge a c₀ (not_lt_of_gt hgt), hbelow a hgt]
  have hM₁_r₀c₀ : M₁ r₀ c₀ ≠ 0 := by
    rw [hM₁_ge r₀ c₀ (lt_irrefl _)]; exact hc₀_mem
  -- Step 2: clear entries to the right of `(r₀, c₀)` by right-multiplying by `R`
  let Rmat : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of fun u v =>
      (if u = v then (1 : K) else 0) + (if u = c₀ ∧ c₀ < v then M₁ r₀ v / M₁ r₀ c₀ else 0)
  have hR_up : ∀ i j : Fin 4, j < i → Rmat i j = 0 := by
    intro i j hji
    have h1 : i ≠ j := ne_of_gt hji
    have h2 : ¬ (i = c₀ ∧ c₀ < j) := fun ⟨h1', h2'⟩ => by subst h1'; exact lt_asymm hji h2'
    simp [Rmat, h1, h2]
  have hR_det : Rmat.det = 1 := by
    rw [det_of_upper _ hR_up]
    have hd (i : Fin 4) : Rmat i i = 1 := by
      have hne : ¬ (i = c₀ ∧ c₀ < i) := fun ⟨h1, h2⟩ => lt_irrefl _ (h1 ▸ h2)
      simp [Rmat, hne]
    simp [hd]
  let R : Mat K := .mk Rmat hR_det
  let M₂ : Mat K := M₁ * R
  have hM₂_apply (u v : Fin 4) :
      M₂ u v = M₁ u v + if c₀ < v then M₁ u c₀ * (M₁ r₀ v / M₁ r₀ c₀) else 0 := by
    change ∑ t : Fin 4, M₁ u t * Rmat t v = _
    by_cases hv : c₀ < v
    · have hne : c₀ ≠ v := ne_of_lt hv
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c₀⟩)]
      have hrest : ∑ t ∈ (Finset.univ.erase v).erase c₀, M₁ u t * Rmat t v = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht1 : t ≠ c₀ := (Finset.mem_erase.mp ht).1
        have ht2 : t ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        simp [Rmat, ht1, ht2]
      rw [hrest, add_zero]
      have hRv : Rmat v v = 1 := by simp [Rmat, hne.symm]
      have hRc : Rmat c₀ v = M₁ r₀ v / M₁ r₀ c₀ := by simp [Rmat, hne, hv]
      rw [hRv, hRc, mul_one, ite_eq_left hv]
    · rw [Finset.sum_eq_single v]
      · simp [Rmat, hv]
      · intro t _ htv; simp [Rmat, htv, hv]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hM₂_ne_r₀ (u v : Fin 4) (hu : u ≠ r₀) : M₂ u v = M₁ u v := by
    rw [hM₂_apply, hM₁_c₀ u hu, zero_mul, ite_self, add_zero]
  refine ⟨L, R, hL_up, hR_up, fun r hr => ?_⟩
  by_cases hrr₀ : r = r₀
  · subst hrr₀
    refine ⟨c₀, ?_, ?_, ?_⟩
    · rw [hM₂_apply, ite_eq_right (lt_irrefl _), add_zero]; exact hM₁_r₀c₀
    · intro b hbc
      rcases lt_or_gt_of_ne hbc with hlt | hgt
      · rw [hM₂_apply, ite_eq_right (not_lt_of_gt hlt), add_zero, hM₁_ge r₀ b (lt_irrefl _),
          hc₀_min b hlt]
      · rw [hM₂_apply, ite_eq_left hgt, mul_div_cancel₀ _ hM₁_r₀c₀, CharTwo.add_self_eq_zero]
    · intro a ha
      rw [hM₂_ne_r₀ a c₀ ha, hM₁_c₀ a ha]
  · have hgt : 4 - k ≤ r.val := by
      have hne : r.val ≠ 3 - k := fun h => hrr₀ (Fin.ext h)
      omega
    obtain ⟨c, hrc, hrb, hac⟩ := hM r hgt
    have hr_nlt : ¬ r < r₀ := by
      intro h
      have hlt : r.val < 3 - k := h
      omega
    have hcc0 : c ≠ c₀ := by
      intro heq; subst heq
      exact hc₀_mem (hac r₀ (Ne.symm hrr₀))
    refine ⟨c, ?_, ?_, ?_⟩
    · rw [hM₂_ne_r₀ r c hrr₀, hM₁_ge r c hr_nlt]; exact hrc
    · intro b hbc
      rw [hM₂_ne_r₀ r b hrr₀, hM₁_ge r b hr_nlt]; exact hrb b hbc
    · intro a har
      by_cases har₀ : a = r₀
      · subst har₀
        rcases lt_or_gt_of_ne hcc0 with hlt | hgt'
        · rw [hM₂_apply, ite_eq_right (not_lt_of_gt hlt), add_zero, hM₁_ge r₀ c (lt_irrefl _),
            hc₀_min c hlt]
        · rw [hM₂_apply, ite_eq_left hgt', mul_div_cancel₀ _ hM₁_r₀c₀, CharTwo.add_self_eq_zero]
      · rw [hM₂_ne_r₀ a c har₀, hM₁_apply, hac r₀ (Ne.symm hrr₀), mul_zero, ite_self, add_zero]
        exact hac a har

theorem bruhat_exists (M : Mat K) :
    ∃ (b₁ b₂ : Mat K) (σ : Equiv.Perm (Fin 4)),
      IsUpper K b₁ ∧ IsUpper K b₂ ∧ b₁ * M * b₂ = permMat K σ := by
  have hclear : ∀ k ≤ 4, ∃ (b₁ b₂ : Mat K), IsUpper K b₁ ∧ IsUpper K b₂ ∧
      Cleared K k (b₁ * M * b₂) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, 1, isUpper_one K, isUpper_one K, fun r hr => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨b₁, b₂, hb₁, hb₂, hcl⟩ := ih (by omega)
      obtain ⟨L, R, hL, hR, hcl'⟩ := bruhat_step K k (by omega) (b₁ * M * b₂) hcl
      refine ⟨L * b₁, b₂ * R, isUpper_mul K hL hb₁, isUpper_mul K hb₂ hR, ?_⟩
      simpa [mul_assoc] using hcl'
  obtain ⟨b₁, b₂, hb₁, hb₂, hcl⟩ := hclear 4 le_rfl
  set M' := b₁ * M * b₂
  choose f hf_ne hf_row hf_col using fun r : Fin 4 => hcl r (Nat.zero_le _)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    by_contra hne
    exact hf_ne r₁ (heq ▸ hf_col r₂ r₁ hne)
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hdet : ∏ r : Fin 4, M' r (σ r) = 1 := by
    have hd := M'.prop
    rw [Matrix.det_apply, Finset.sum_eq_single σ⁻¹] at hd
    · rw [zunits_smul_charTwo] at hd
      have hre : ∏ i : Fin 4, M' (σ⁻¹ i) i = ∏ r : Fin 4, M' r (σ r) :=
        Fintype.prod_equiv σ⁻¹ _ _ (fun i => by simp)
      exact hre.symm.trans hd
    · intro τ _ hτ
      have hex : ∃ i : Fin 4, i ≠ σ (τ i) := by
        by_contra h; push Not at h
        exact hτ (Equiv.Perm.ext fun i => σ.injective ((h i).symm.trans (σ.apply_symm_apply i).symm))
      obtain ⟨i, hi⟩ := hex
      have hp0 : ∏ j : Fin 4, M' (τ j) j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (hf_row (τ i) i hi)
      change Equiv.Perm.sign τ • (∏ j : Fin 4, M' (τ j) j) = 0
      rw [hp0, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  let D : Mat K := .mk (Matrix.diagonal fun r : Fin 4 => (M' r (σ r))⁻¹) (by
    rw [Matrix.det_diagonal, Finset.prod_inv_distrib, hdet, inv_one])
  have hD_up : IsUpper K D := fun i j hji => by
    change Matrix.diagonal _ i j = 0
    rw [Matrix.diagonal_apply, ite_eq_right (ne_of_gt hji)]
  have hDM' : D * M' = permMat K σ := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change ∑ k : Fin 4, Matrix.diagonal (fun r : Fin 4 => (M' r (σ r))⁻¹) i k * M' k j =
      permMat K σ i j
    rw [Finset.sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq, permMat_apply]
      by_cases h : j = σ i
      · subst h; rw [ite_eq_left rfl, inv_mul_cancel₀ (show M' i (σ i) ≠ 0 from hf_ne i)]
      · rw [ite_eq_right h, show M' i j = 0 from hf_row i j h, mul_zero]
    · intro k _ hki; rw [Matrix.diagonal_apply_ne _ hki.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  refine ⟨D * b₁, b₂, σ, isUpper_mul K hD_up hb₁, hb₂, ?_⟩
  simpa [M', mul_assoc] using hDM'

private theorem perm_exists_inversion {σ : Equiv.Perm (Fin 4)} (hσ : σ ≠ 1) :
    ∃ i j : Fin 4, i < j ∧ σ j < σ i := by
  by_contra h
  push Not at h
  have hmono : StrictMono σ := fun i j hij =>
    lt_of_le_of_ne (h i j hij) (σ.injective.ne (ne_of_lt hij))
  have hid : ∀ i : Fin 4, σ i = i := by
    have hle : ∀ i : Fin 4, i ≤ σ i := fun i => hmono.id_le i
    have hsum : ∑ i : Fin 4, (σ i).val = ∑ i : Fin 4, i.val :=
      Fintype.sum_equiv σ _ _ (fun _ => rfl)
    have hlt_imp : ∀ i : Fin 4, ¬ i.val < (σ i).val := by
      intro i hlt
      have hgt : ∑ j : Fin 4, j.val < ∑ j : Fin 4, (σ j).val :=
        Finset.sum_lt_sum (fun j _ => Fin.le_iff_val_le_val.mp (hle j))
          ⟨i, Finset.mem_univ _, hlt⟩
      omega
    intro i
    have h1 : i.val ≤ (σ i).val := Fin.le_iff_val_le_val.mp (hle i)
    have h2 := hlt_imp i
    exact Fin.ext (by omega)
  exact hσ (Equiv.Perm.ext hid)

/-! ### Borel maximality and `stdFlag` -/

theorem upper_borel [Infinite K] : (group K).Borel (upperSubgroup K) := by
  refine ⟨⟨upper_closed K, upper_connected K, upper_solvable K⟩, fun C hc hBC => ?_⟩
  apply le_antisymm _ hBC
  intro g hg
  by_contra hnot
  exfalso
  obtain ⟨b₁, b₂, σ, hb₁, hb₂, heq⟩ := bruhat_exists K (points K K g)
  have hσ1 : σ ≠ 1 := by
    intro h1
    rw [h1, permMat_one] at heq
    have hg_eq : points K K g = b₁⁻¹ * b₂⁻¹ := by
      calc points K K g = b₁⁻¹ * (b₁ * points K K g * b₂) * b₂⁻¹ := by group
        _ = b₁⁻¹ * 1 * b₂⁻¹ := by rw [heq]
        _ = b₁⁻¹ * b₂⁻¹ := by rw [mul_one]
    have hgu : g ∈ upperSubgroup K := by
      change IsUpper K (points K K g)
      rw [hg_eq]
      exact isUpper_mul K (isUpper_inv K hb₁) (isUpper_inv K hb₂)
    exact hnot hgu
  have hpC : permPt K σ ∈ C := by
    have hb₁' : (points K K).symm b₁ ∈ C := hBC (by
      change IsUpper K (points K K ((points K K).symm b₁))
      rwa [MulEquiv.apply_symm_apply])
    have hb₂' : (points K K).symm b₂ ∈ C := hBC (by
      change IsUpper K (points K K ((points K K).symm b₂))
      rwa [MulEquiv.apply_symm_apply])
    have hmul : (points K K).symm b₁ * g * (points K K).symm b₂ = permPt K σ := by
      apply (points K K).injective
      rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, permPt,
        MulEquiv.apply_symm_apply]
      exact heq
    rw [← hmul]
    exact C.mul_mem (C.mul_mem hb₁' hg) hb₂'
  obtain ⟨i, j, hij, hinv⟩ := perm_exists_inversion hσ1
  have hpos : ∀ x : K, transvecPt K (ne_of_lt hij) x ∈ C :=
    fun x => hBC (upper_transvec K hij x)
  have hneg : ∀ x : K, transvecPt K (ne_of_lt hij).symm x ∈ C := by
    intro x
    have hup : transvecPt K (ne_of_lt hinv) x ∈ C := hBC (upper_transvec K hinv x)
    have hconj : permPt K σ * transvecPt K (ne_of_lt hinv) x * (permPt K σ)⁻¹ =
        transvecPt K (ne_of_lt hij).symm x := by
      apply (points K K).injective
      rw [map_mul, map_mul, map_inv, permPt, MulEquiv.apply_symm_apply, points_transvecPt,
        points_transvecPt, permMat_conj_transvec]
      apply Matrix.SpecialLinearGroup.ext
      intro u v
      simp [transvec_apply]
    rw [← hconj]
    exact C.mul_mem (C.mul_mem hpC hup) (C.inv_mem hpC)
  exact not_solvable_of_pair K (ne_of_lt hij) hpos hneg hc.2.2

theorem lower_eq_comap :
    lowerSubgroup K = (upperSubgroup K).comap (conjugate (w0Pt K)).point := by
  ext g
  rw [Subgroup.mem_comap]
  have hw0_invol (a : Fin 4) : w0Perm (w0Perm a) = a := Fin.ext (by dsimp [w0Perm]; omega)
  have hconj (i j : Fin 4) :
      points K K ((conjugate (w0Pt K)).point g) i j =
        points K K g (w0Perm i) (w0Perm j) := by
    rw [conjugate_point, map_mul, map_mul, map_inv]
    have hb : points K K (base K (w0Pt K)) = w0Mat K := MulEquiv.apply_symm_apply _ _
    rw [hb, w0Mat_inv, w0Mat]
    change ∑ r : Fin 4, (∑ k : Fin 4, permMat K w0Perm i k * points K K g k r) *
      permMat K w0Perm r j = _
    rw [Finset.sum_eq_single (w0Perm j)]
    · rw [Finset.sum_eq_single (w0Perm i)]
      · rw [permMat_apply, permMat_apply, hw0_invol, ite_eq_left rfl, ite_eq_left rfl,
          one_mul, mul_one]
      · intro k _ hk; rw [permMat_apply, ite_eq_right hk, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      have hne : j ≠ w0Perm r := fun h => hr (by rw [h, hw0_invol])
      rw [permMat_apply, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · intro hl i j hji
    rw [hconj]
    exact hl (w0Perm i) (w0Perm j) (by simp [w0Perm, Fin.lt_def]; omega)
  · intro hu i j hij
    have h1 := hu (w0Perm i) (w0Perm j) (by simp [w0Perm, Fin.lt_def]; omega)
    rw [hconj, hw0_invol, hw0_invol] at h1
    exact h1

theorem lower_borel [Infinite K] : (group K).Borel (lowerSubgroup K) := by
  rw [lower_eq_comap]
  exact (upper_borel K).transport (w0Pt K)

abbrev stdFlag [Infinite K] : (group K).Flag where
  rank := 3
  T := stdTorus K
  maximal := stdTorus_maximal K
  plus := upperSubgroup K
  minus := lowerSubgroup K
  positive := upper_borel K
  negative := lower_borel K
  opposite := upper_inf_lower K

end
end CharTwo.G2SL4.SL4
