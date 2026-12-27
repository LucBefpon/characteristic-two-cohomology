import CharTwo.ExampleSL3Torus

/-!
# The standard flag of SL₃

Over an infinite field of characteristic two, any subgroup strictly containing
the upper-triangular subgroup `B` reduces by elementary `B`-multiplications to
one of the five nontrivial permutation matrices, hence contains a pair of
opposite root subgroups `T_{ij}(K)` and `T_{ji}(K)`. Since `SL₂(K)` is perfect,
no such subgroup is solvable. Conjugation by the anti-diagonal permutation
matrix transports `B` to the opposite lower-triangular Borel `B⁻`, yielding
`stdFlag : (group K).Flag`.
-/
namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice
open scoped commutatorElement
variable (K : Type) [Field K] [CharP K 2]

def w0Mat : Mat K :=
  .mk !![0, 0, 1; 0, 1, 0; 1, 0, 0] (by rw [Matrix.det_fin_three]; simp)

def s1Mat : Mat K :=
  .mk !![0, 1, 0; 1, 0, 0; 0, 0, 1] (by rw [Matrix.det_fin_three]; simp)

def s2Mat : Mat K :=
  .mk !![1, 0, 0; 0, 0, 1; 0, 1, 0] (by rw [Matrix.det_fin_three]; simp)

def c1Mat : Mat K :=
  .mk !![0, 1, 0; 0, 0, 1; 1, 0, 0] (by rw [Matrix.det_fin_three]; simp)

def c2Mat : Mat K :=
  .mk !![0, 0, 1; 1, 0, 0; 0, 1, 0] (by rw [Matrix.det_fin_three]; simp)

def w0Pt : (group K).Point K := (points K K).symm (w0Mat K)
def s1Pt : (group K).Point K := (points K K).symm (s1Mat K)
def s2Pt : (group K).Point K := (points K K).symm (s2Mat K)
def c1Pt : (group K).Point K := (points K K).symm (c1Mat K)
def c2Pt : (group K).Point K := (points K K).symm (c2Mat K)

def transvecPt {i j : Fin 3} (hij : i ≠ j) (c : K) : (group K).Point K :=
  (points K K).symm (transvec hij c)

omit [CharP K 2] in
theorem points_transvecPt {i j : Fin 3} (hij : i ≠ j) (c : K) :
    points K K (transvecPt K hij c) = transvec hij c :=
  MulEquiv.apply_symm_apply _ _

theorem w0Mat_inv : (w0Mat K)⁻¹ = w0Mat K := by
  apply inv_eq_of_mul_eq_one_right
  apply Matrix.SpecialLinearGroup.ext
  intro i j; rw [mul_apply]; fin_cases i <;> fin_cases j <;> simp [w0Mat]

theorem s1Mat_inv : (s1Mat K)⁻¹ = s1Mat K := by
  apply inv_eq_of_mul_eq_one_right
  apply Matrix.SpecialLinearGroup.ext
  intro i j; rw [mul_apply]; fin_cases i <;> fin_cases j <;> simp [s1Mat]

theorem s2Mat_inv : (s2Mat K)⁻¹ = s2Mat K := by
  apply inv_eq_of_mul_eq_one_right
  apply Matrix.SpecialLinearGroup.ext
  intro i j; rw [mul_apply]; fin_cases i <;> fin_cases j <;> simp [s2Mat]

theorem c1Mat_inv : (c1Mat K)⁻¹ = c2Mat K := by
  apply inv_eq_of_mul_eq_one_right
  apply Matrix.SpecialLinearGroup.ext
  intro i j; rw [mul_apply]; fin_cases i <;> fin_cases j <;> simp [c1Mat, c2Mat]

theorem c2Mat_inv : (c2Mat K)⁻¹ = c1Mat K := by
  apply inv_eq_of_mul_eq_one_right
  apply Matrix.SpecialLinearGroup.ext
  intro i j; rw [mul_apply]; fin_cases i <;> fin_cases j <;> simp [c1Mat, c2Mat]

omit [CharP K 2] in
theorem upper_transvec {i j : Fin 3} (hlt : i < j) (c : K) :
    transvecPt K (ne_of_lt hlt) c ∈ upperSubgroup K := by
  have h (u v : Fin 3) (huv : v < u) : points K K (transvecPt K (ne_of_lt hlt) c) u v = 0 := by
    rw [points_transvecPt, transvec_apply]
    have h1 : u ≠ v := ne_of_gt huv
    have h2 : ¬ (i = u ∧ j = v) := fun ⟨hi, hj⟩ => by subst hi hj; exact lt_asymm hlt huv
    simp [h1, h2]
  exact ⟨h 1 0 (by decide), h 2 0 (by decide), h 2 1 (by decide)⟩

omit [CharP K 2] in
private theorem single_mul_single_SL {i j k l : Fin 3} (a b : K) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else (0 : Matrix (Fin 3) (Fin 3) K) := by
  ext u v
  rw [Matrix.mul_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · simp only [Matrix.single_apply]; split_ifs <;> simp_all
    · intro r _ hrj; simp [hrj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right hjk]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [Matrix.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.2.trans h2.1.symm) hjk
    all_goals simp

omit [CharP K 2] in
private theorem transvec_add {i j : Fin 3} (hij : i ≠ j) (a b : K) :
    transvec hij a * transvec hij b = transvec hij (a + b) := by
  apply Matrix.SpecialLinearGroup.ext
  intro u v
  change (((1 : Matrix (Fin 3) (Fin 3) K) + Matrix.single i j a) *
      ((1 : Matrix (Fin 3) (Fin 3) K) + Matrix.single i j b)) u v =
    ((1 : Matrix (Fin 3) (Fin 3) K) + Matrix.single i j (a + b)) u v
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    single_mul_single_SL, ite_eq_right hij.symm, add_zero, add_assoc]
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

private def weylPair {i j : Fin 3} (hij : i ≠ j) (u : K) : (group K).Point K :=
  transvecPt K hij u * transvecPt K hij.symm u⁻¹ * transvecPt K hij u

private def diagPairPt {i j : Fin 3} (hij : i ≠ j) (u : K) : (group K).Point K :=
  weylPair K hij u * weylPair K hij 1

private theorem weylPair_apply {i j : Fin 3} (hij : i ≠ j) {c : K} (hc : c ≠ 0) (r s : Fin 3) :
    points K K (weylPair K hij c) r s =
      if r = i ∧ s = j then c else if r = j ∧ s = i then c⁻¹ else
      if r = s ∧ r ≠ i ∧ r ≠ j then 1 else 0 := by
  have ht (x y : Fin 3) (hxy : x ≠ y) (z : K) :
      (points K K (transvecPt K hxy z)).val =
        (1 : Matrix (Fin 3) (Fin 3) K) + Matrix.single x y z := by
    rw [points_transvecPt]; rfl
  have hval : (points K K (weylPair K hij c)).val =
      (1 : Matrix (Fin 3) (Fin 3) K) + Matrix.single i j c + Matrix.single j i c⁻¹ +
        Matrix.single i i 1 + Matrix.single j j 1 := by
    simp only [weylPair, map_mul, Matrix.SpecialLinearGroup.coe_mul, ht, add_mul, mul_add,
      one_mul, mul_one, single_mul_single_SL, ite_true, hij.symm, ite_false, add_zero]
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

private theorem diagPairPt_apply {i j : Fin 3} (hij : i ≠ j) {u : K} (hu : u ≠ 0) (a b : Fin 3) :
    points K K (diagPairPt K hij u) a b =
      if a = b then (if a = i then u else if a = j then u⁻¹ else 1) else 0 := by
  rw [diagPairPt, map_mul]
  change ∑ k : Fin 3, points K K (weylPair K hij u) a k * points K K (weylPair K hij 1) k b = _
  by_cases hai : a = i
  · subst hai
    rw [Finset.sum_eq_single j]
    · rw [weylPair_apply K hij hu, weylPair_apply K hij one_ne_zero]
      by_cases hbi : b = a
      · subst hbi; simp [hij.symm]
      · simp [hij.symm, hbi, Ne.symm hbi]
    · intro k _ hkj
      rw [weylPair_apply K hij hu]
      simp [hkj, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · by_cases haj : a = j
    · subst haj
      rw [Finset.sum_eq_single i]
      · rw [weylPair_apply K hij hu, weylPair_apply K hij one_ne_zero]
        by_cases hbj : b = a
        · subst hbj; simp [hij, hij.symm]
        · simp [hij, hbj, Ne.symm hbj]
      · intro k _ hki
        rw [weylPair_apply K hij hu]
        simp [hki, hij.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.sum_eq_single a]
      · rw [weylPair_apply K hij hu, weylPair_apply K hij one_ne_zero]
        by_cases hab : a = b
        · subst hab; simp [hai, haj]
        · simp [hai, haj, hab]
      · intro k _ hka
        rw [weylPair_apply K hij hu]
        simp [hai, haj, Ne.symm hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha

private theorem diagPairPt_comm {i j : Fin 3} (hij : i ≠ j) {u : K} (hu : u ≠ 0) (x : K) :
    ⁅diagPairPt K hij u, transvecPt K hij x⁆ = transvecPt K hij ((u ^ 2 + 1) * x) := by
  apply (points K K).injective
  have hinv : (diagPairPt K hij u)⁻¹ = diagPairPt K hij u⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    apply (points K K).injective
    apply Matrix.SpecialLinearGroup.ext
    intro a b
    rw [map_mul, map_one]
    change ∑ k : Fin 3, points K K (diagPairPt K hij u) a k *
      points K K (diagPairPt K hij u⁻¹) k b = (1 : Matrix (Fin 3) (Fin 3) K) a b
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
    change ∑ r : Fin 3, (∑ k : Fin 3, points K K (diagPairPt K hij u) a k * transvec hij x k r) *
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
    {i j : Fin 3} (hij : i ≠ j)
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
      have mem_comm (a b : Fin 3) (hab : a ≠ b)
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

omit [CharP K 2] in
private theorem conj_perm_transvec {p : Mat K} {i j a b : Fin 3} (hij : i ≠ j) (hab : a ≠ b)
    (h : ∀ x : K, p * transvec hij x * p⁻¹ = transvec hab x)
    {C : Subgroup ((group K).Point K)} (hp : (points K K).symm p ∈ C)
    (h1 : ∀ x : K, transvecPt K hij x ∈ C) (x : K) :
    transvecPt K hab x ∈ C := by
  have heq : (points K K).symm p * transvecPt K hij x * ((points K K).symm p)⁻¹ =
      transvecPt K hab x := by
    apply (points K K).injective
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, points_transvecPt,
      points_transvecPt, h x]
  rw [← heq]
  exact C.mul_mem (C.mul_mem hp (h1 x)) (C.inv_mem hp)

omit [CharP K 2] in
private theorem diag_left_mem {C : Subgroup ((group K).Point K)} (hBC : upperSubgroup K ≤ C)
    (d₀ d₁ d₂ : K) (hd : d₀ * d₁ * d₂ = 1) :
    (points K K).symm (.mk (Matrix.diagonal ![d₀, d₁, d₂])
      (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hd)) ∈ C := by
  apply hBC
  refine ⟨?_, ?_, ?_⟩ <;> simp

private theorem cancel_div {a b : K} (hb : b ≠ 0) : a + a / b * b = 0 := by
  rw [div_mul_cancel₀ _ hb, CharTwo.add_self_eq_zero]

private theorem cancel_div_l {a b : K} (hb : b ≠ 0) : b * (a / b) + a = 0 := by
  rw [mul_div_cancel₀ _ hb, CharTwo.add_self_eq_zero]

private theorem bruhat_case1 {C : Subgroup ((group K).Point K)} (hBC : upperSubgroup K ≤ C)
    {M : Mat K} (hM : (points K K).symm M ∈ C) (h20 : M 2 0 ≠ 0) :
    w0Pt K ∈ C ∨ c1Pt K ∈ C := by
  have hL {i j : Fin 3} (hlt : i < j) (c : K) {m : Mat K} (hm : (points K K).symm m ∈ C) :
      (points K K).symm (transvec (ne_of_lt hlt) c * m) ∈ C := by
    rw [map_mul]; exact C.mul_mem (hBC (upper_transvec K hlt c)) hm
  have hR {i j : Fin 3} (hlt : i < j) (c : K) {m : Mat K} (hm : (points K K).symm m ∈ C) :
      (points K K).symm (m * transvec (ne_of_lt hlt) c) ∈ C := by
    rw [map_mul]; exact C.mul_mem hm (hBC (upper_transvec K hlt c))
  let M1 := transvec (show (0 : Fin 3) ≠ 2 by decide) (M 0 0 / M 2 0) *
    (transvec (show (1 : Fin 3) ≠ 2 by decide) (M 1 0 / M 2 0) * M) *
    transvec (show (0 : Fin 3) ≠ 1 by decide) (M 2 1 / M 2 0) *
    transvec (show (0 : Fin 3) ≠ 2 by decide) (M 2 2 / M 2 0)
  have hM1 : (points K K).symm M1 ∈ C :=
    hR (by decide) _ (hR (by decide) _ (hL (by decide) _ (hL (by decide) _ hM)))
  have e1 : M1 0 0 = 0 ∧ M1 1 0 = 0 ∧ M1 2 0 = M 2 0 ∧ M1 2 1 = 0 ∧ M1 2 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [M1, mul_apply, transvec_apply, cancel_div K h20]
    · simp [M1, mul_apply, transvec_apply, cancel_div K h20]
    · simp [M1, mul_apply, transvec_apply]
    · simp [M1, mul_apply, transvec_apply, cancel_div_l K h20]
    · simp [M1, mul_apply, transvec_apply, cancel_div_l K h20]
  by_cases h11 : M1 1 1 ≠ 0
  · left
    let M2 := transvec (show (0 : Fin 3) ≠ 1 by decide) (M1 0 1 / M1 1 1) * M1 *
      transvec (show (1 : Fin 3) ≠ 2 by decide) (M1 1 2 / M1 1 1)
    have hM2 : (points K K).symm M2 ∈ C := hR (by decide) _ (hL (by decide) _ hM1)
    have e2 : M2 0 0 = 0 ∧ M2 0 1 = 0 ∧ M2 1 0 = 0 ∧ M2 1 1 = M1 1 1 ∧ M2 1 2 = 0 ∧
        M2 2 0 = M 2 0 ∧ M2 2 1 = 0 ∧ M2 2 2 = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [M2, mul_apply, transvec_apply, e1.1, e1.2.1]
      · simp [M2, mul_apply, transvec_apply, cancel_div K h11]
      · simp [M2, mul_apply, transvec_apply, e1.2.1]
      · simp [M2, mul_apply, transvec_apply]
      · simp [M2, mul_apply, transvec_apply, cancel_div_l K h11]
      · simp [M2, mul_apply, transvec_apply, e1.2.2.1]
      · simp [M2, mul_apply, transvec_apply, e1.2.2.2.1]
      · simp [M2, mul_apply, transvec_apply, e1.2.2.2.1, e1.2.2.2.2]
    have hdet : M2 0 2 * M2 1 1 * M2 2 0 = 1 := by
      have hd := M2.prop; rw [Matrix.det_fin_three] at hd
      simp only [e2.1, e2.2.1, e2.2.2.1, e2.2.2.2.2.1, e2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2,
        mul_zero, zero_mul, add_zero, sub_zero, zero_sub, CharTwo.neg_eq] at hd
      exact hd
    have h02' : M2 0 2 ≠ 0 := fun h => by rw [h, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
    have hinv : (M2 0 2)⁻¹ * (M2 1 1)⁻¹ * (M2 2 0)⁻¹ = 1 := by
      rw [← mul_inv, ← mul_inv, hdet, inv_one]
    have hW : (points K K).symm (.mk (Matrix.diagonal ![(M2 0 2)⁻¹, (M2 1 1)⁻¹, (M2 2 0)⁻¹])
        (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hinv) * M2) ∈ C := by
      rw [map_mul]; exact C.mul_mem (diag_left_mem K hBC _ _ _ hinv) hM2
    have heq : (Matrix.SpecialLinearGroup.mk (Matrix.diagonal ![(M2 0 2)⁻¹, (M2 1 1)⁻¹, (M2 2 0)⁻¹])
        (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hinv)) * M2 = w0Mat K := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j; rw [mul_apply]
      fin_cases i <;> fin_cases j <;>
        simp [w0Mat, e2.1, e2.2.1, e2.2.2.1, e2.2.2.2.1, e2.2.2.2.2.1, e2.2.2.2.2.2.1,
          e2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2, h02', h11, h20]
    rwa [heq] at hW
  · right
    push Not at h11
    have hdet : M1 0 1 * M1 1 2 * M1 2 0 = 1 := by
      have hd := M1.prop; rw [Matrix.det_fin_three] at hd
      simp only [e1.1, e1.2.1, e1.2.2.2.1, e1.2.2.2.2, h11, mul_zero, zero_mul,
        add_zero, zero_add, sub_zero] at hd
      exact hd
    have h01' : M1 0 1 ≠ 0 := fun h => by rw [h, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
    have h12' : M1 1 2 ≠ 0 := fun h => by rw [h, mul_zero, zero_mul] at hdet; exact zero_ne_one hdet
    let M2 := M1 * transvec (show (1 : Fin 3) ≠ 2 by decide) (M1 0 2 / M1 0 1)
    have hM2 : (points K K).symm M2 ∈ C := hR (by decide) _ hM1
    have e2 : M2 0 0 = 0 ∧ M2 0 1 = M1 0 1 ∧ M2 0 2 = 0 ∧ M2 1 0 = 0 ∧ M2 1 1 = 0 ∧
        M2 1 2 = M1 1 2 ∧ M2 2 0 = M 2 0 ∧ M2 2 1 = 0 ∧ M2 2 2 = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [M2, mul_apply, transvec_apply, e1.1]
      · simp [M2, mul_apply, transvec_apply]
      · simp [M2, mul_apply, transvec_apply, cancel_div_l K h01']
      · simp [M2, mul_apply, transvec_apply, e1.2.1]
      · simp [M2, mul_apply, transvec_apply, h11]
      · simp [M2, mul_apply, transvec_apply, h11]
      · simp [M2, mul_apply, transvec_apply, e1.2.2.1]
      · simp [M2, mul_apply, transvec_apply, e1.2.2.2.1]
      · simp [M2, mul_apply, transvec_apply, e1.2.2.2.1, e1.2.2.2.2]
    have hinv : (M1 0 1)⁻¹ * (M1 1 2)⁻¹ * (M 2 0)⁻¹ = 1 := by
      rw [← mul_inv, ← mul_inv, ← e1.2.2.1, hdet, inv_one]
    have hW : (points K K).symm (.mk (Matrix.diagonal ![(M1 0 1)⁻¹, (M1 1 2)⁻¹, (M 2 0)⁻¹])
        (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hinv) * M2) ∈ C := by
      rw [map_mul]; exact C.mul_mem (diag_left_mem K hBC _ _ _ hinv) hM2
    have heq : (Matrix.SpecialLinearGroup.mk (Matrix.diagonal ![(M1 0 1)⁻¹, (M1 1 2)⁻¹, (M 2 0)⁻¹])
        (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hinv)) * M2 = c1Mat K := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j; rw [mul_apply]
      fin_cases i <;> fin_cases j <;>
        simp [c1Mat, e2.1, e2.2.1, e2.2.2.1, e2.2.2.2.1, e2.2.2.2.2.1, e2.2.2.2.2.2.1,
          e2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2.2, h01', h12', h20]
    rwa [heq] at hW

private theorem bruhat_case2 {C : Subgroup ((group K).Point K)} (hBC : upperSubgroup K ≤ C)
    {M : Mat K} (hM : (points K K).symm M ∈ C) (h20 : M 2 0 = 0) (h21 : M 2 1 ≠ 0) :
    c2Pt K ∈ C ∨ s2Pt K ∈ C := by
  have hL {i j : Fin 3} (hlt : i < j) (c : K) {m : Mat K} (hm : (points K K).symm m ∈ C) :
      (points K K).symm (transvec (ne_of_lt hlt) c * m) ∈ C := by
    rw [map_mul]; exact C.mul_mem (hBC (upper_transvec K hlt c)) hm
  have hR {i j : Fin 3} (hlt : i < j) (c : K) {m : Mat K} (hm : (points K K).symm m ∈ C) :
      (points K K).symm (m * transvec (ne_of_lt hlt) c) ∈ C := by
    rw [map_mul]; exact C.mul_mem hm (hBC (upper_transvec K hlt c))
  let M1 := transvec (show (0 : Fin 3) ≠ 2 by decide) (M 0 1 / M 2 1) *
    (transvec (show (1 : Fin 3) ≠ 2 by decide) (M 1 1 / M 2 1) * M) *
    transvec (show (1 : Fin 3) ≠ 2 by decide) (M 2 2 / M 2 1)
  have hM1 : (points K K).symm M1 ∈ C :=
    hR (by decide) _ (hL (by decide) _ (hL (by decide) _ hM))
  have e1 : M1 0 1 = 0 ∧ M1 1 1 = 0 ∧ M1 2 0 = 0 ∧ M1 2 1 = M 2 1 ∧ M1 2 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [M1, mul_apply, transvec_apply, cancel_div K h21]
    · simp [M1, mul_apply, transvec_apply, cancel_div K h21]
    · simp [M1, mul_apply, transvec_apply, h20]
    · simp [M1, mul_apply, transvec_apply]
    · simp [M1, mul_apply, transvec_apply, cancel_div_l K h21]
  by_cases h10 : M1 1 0 ≠ 0
  · left
    let M2 := transvec (show (0 : Fin 3) ≠ 1 by decide) (M1 0 0 / M1 1 0) * M1 *
      transvec (show (0 : Fin 3) ≠ 2 by decide) (M1 1 2 / M1 1 0)
    have hM2 : (points K K).symm M2 ∈ C := hR (by decide) _ (hL (by decide) _ hM1)
    have e2 : M2 0 0 = 0 ∧ M2 0 1 = 0 ∧ M2 1 0 = M1 1 0 ∧ M2 1 1 = 0 ∧ M2 1 2 = 0 ∧
        M2 2 0 = 0 ∧ M2 2 1 = M 2 1 ∧ M2 2 2 = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [M2, mul_apply, transvec_apply, cancel_div K h10]
      · simp [M2, mul_apply, transvec_apply, e1.1, e1.2.1]
      · simp [M2, mul_apply, transvec_apply]
      · simp [M2, mul_apply, transvec_apply, e1.2.1]
      · simp [M2, mul_apply, transvec_apply, cancel_div_l K h10]
      · simp [M2, mul_apply, transvec_apply, e1.2.2.1]
      · simp [M2, mul_apply, transvec_apply, e1.2.2.2.1]
      · simp [M2, mul_apply, transvec_apply, e1.2.2.1, e1.2.2.2.2]
    have hdet : M2 0 2 * M2 1 0 * M2 2 1 = 1 := by
      have hd := M2.prop; rw [Matrix.det_fin_three] at hd
      simp only [e2.1, e2.2.1, e2.2.2.2.1, e2.2.2.2.2.1, e2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero] at hd
      exact hd
    have h02' : M2 0 2 ≠ 0 := fun h => by rw [h, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
    have hinv : (M2 0 2)⁻¹ * (M2 1 0)⁻¹ * (M2 2 1)⁻¹ = 1 := by
      rw [← mul_inv, ← mul_inv, hdet, inv_one]
    have hW : (points K K).symm (.mk (Matrix.diagonal ![(M2 0 2)⁻¹, (M2 1 0)⁻¹, (M2 2 1)⁻¹])
        (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hinv) * M2) ∈ C := by
      rw [map_mul]; exact C.mul_mem (diag_left_mem K hBC _ _ _ hinv) hM2
    have heq : (Matrix.SpecialLinearGroup.mk (Matrix.diagonal ![(M2 0 2)⁻¹, (M2 1 0)⁻¹, (M2 2 1)⁻¹])
        (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hinv)) * M2 = c2Mat K := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j; rw [mul_apply]
      fin_cases i <;> fin_cases j <;>
        simp [c2Mat, e2.1, e2.2.1, e2.2.2.1, e2.2.2.2.1, e2.2.2.2.2.1, e2.2.2.2.2.2.1,
          e2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2, h02', h10, h21]
    rwa [heq] at hW
  · right
    push Not at h10
    have hdet : M1 0 0 * M1 1 2 * M1 2 1 = 1 := by
      have hd := M1.prop; rw [Matrix.det_fin_three] at hd
      simp only [e1.1, e1.2.1, e1.2.2.1, e1.2.2.2.2, h10, mul_zero, zero_mul,
        add_zero, sub_zero, zero_sub, CharTwo.neg_eq] at hd
      exact hd
    have h00' : M1 0 0 ≠ 0 := fun h => by rw [h, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
    have h12' : M1 1 2 ≠ 0 := fun h => by rw [h, mul_zero, zero_mul] at hdet; exact zero_ne_one hdet
    let M2 := transvec (show (0 : Fin 3) ≠ 1 by decide) (M1 0 2 / M1 1 2) * M1
    have hM2 : (points K K).symm M2 ∈ C := hL (by decide) _ hM1
    have e2 : M2 0 0 = M1 0 0 ∧ M2 0 1 = 0 ∧ M2 0 2 = 0 ∧ M2 1 0 = 0 ∧ M2 1 1 = 0 ∧
        M2 1 2 = M1 1 2 ∧ M2 2 0 = 0 ∧ M2 2 1 = M 2 1 ∧ M2 2 2 = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [M2, mul_apply, transvec_apply, h10]
      · simp [M2, mul_apply, transvec_apply, e1.1, e1.2.1]
      · simp [M2, mul_apply, transvec_apply, cancel_div K h12']
      · simp [M2, mul_apply, transvec_apply, h10]
      · simp [M2, mul_apply, transvec_apply, e1.2.1]
      · simp [M2, mul_apply, transvec_apply]
      · simp [M2, mul_apply, transvec_apply, e1.2.2.1]
      · simp [M2, mul_apply, transvec_apply, e1.2.2.2.1]
      · simp [M2, mul_apply, transvec_apply, e1.2.2.2.2]
    have hinv : (M1 0 0)⁻¹ * (M1 1 2)⁻¹ * (M 2 1)⁻¹ = 1 := by
      rw [← mul_inv, ← mul_inv, ← e1.2.2.2.1, hdet, inv_one]
    have hW : (points K K).symm (.mk (Matrix.diagonal ![(M1 0 0)⁻¹, (M1 1 2)⁻¹, (M 2 1)⁻¹])
        (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hinv) * M2) ∈ C := by
      rw [map_mul]; exact C.mul_mem (diag_left_mem K hBC _ _ _ hinv) hM2
    have heq : (Matrix.SpecialLinearGroup.mk (Matrix.diagonal ![(M1 0 0)⁻¹, (M1 1 2)⁻¹, (M 2 1)⁻¹])
        (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hinv)) * M2 = s2Mat K := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j; rw [mul_apply]
      fin_cases i <;> fin_cases j <;>
        simp [s2Mat, e2.1, e2.2.1, e2.2.2.1, e2.2.2.2.1, e2.2.2.2.2.1, e2.2.2.2.2.2.1,
          e2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2.2, h00', h12', h21]
    rwa [heq] at hW

private theorem bruhat_case3 {C : Subgroup ((group K).Point K)} (hBC : upperSubgroup K ≤ C)
    {M : Mat K} (hM : (points K K).symm M ∈ C)
    (h20 : M 2 0 = 0) (h21 : M 2 1 = 0) (h10 : M 1 0 ≠ 0) :
    s1Pt K ∈ C := by
  have hL {i j : Fin 3} (hlt : i < j) (c : K) {m : Mat K} (hm : (points K K).symm m ∈ C) :
      (points K K).symm (transvec (ne_of_lt hlt) c * m) ∈ C := by
    rw [map_mul]; exact C.mul_mem (hBC (upper_transvec K hlt c)) hm
  have hR {i j : Fin 3} (hlt : i < j) (c : K) {m : Mat K} (hm : (points K K).symm m ∈ C) :
      (points K K).symm (m * transvec (ne_of_lt hlt) c) ∈ C := by
    rw [map_mul]; exact C.mul_mem hm (hBC (upper_transvec K hlt c))
  let M1 := transvec (show (0 : Fin 3) ≠ 1 by decide) (M 0 0 / M 1 0) * M *
    transvec (show (0 : Fin 3) ≠ 1 by decide) (M 1 1 / M 1 0) *
    transvec (show (0 : Fin 3) ≠ 2 by decide) (M 1 2 / M 1 0)
  have hM1 : (points K K).symm M1 ∈ C :=
    hR (by decide) _ (hR (by decide) _ (hL (by decide) _ hM))
  have e1 : M1 0 0 = 0 ∧ M1 1 0 = M 1 0 ∧ M1 1 1 = 0 ∧ M1 1 2 = 0 ∧
      M1 2 0 = 0 ∧ M1 2 1 = 0 ∧ M1 2 2 = M 2 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [M1, mul_apply, transvec_apply, cancel_div K h10]
    · simp [M1, mul_apply, transvec_apply]
    · simp [M1, mul_apply, transvec_apply, cancel_div_l K h10]
    · simp [M1, mul_apply, transvec_apply, cancel_div_l K h10]
    · simp [M1, mul_apply, transvec_apply, h20]
    · simp [M1, mul_apply, transvec_apply, h20, h21]
    · simp [M1, mul_apply, transvec_apply, h20]
  have hdet : M1 0 1 * M1 1 0 * M1 2 2 = 1 := by
    have hd := M1.prop; rw [Matrix.det_fin_three] at hd
    simp only [e1.1, e1.2.2.1, e1.2.2.2.1, e1.2.2.2.2.1, e1.2.2.2.2.2.1,
      mul_zero, zero_mul, add_zero, sub_zero, zero_sub, CharTwo.neg_eq] at hd
    exact hd
  have h01' : M1 0 1 ≠ 0 := fun h => by rw [h, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
  have h22' : M1 2 2 ≠ 0 := fun h => by rw [h, mul_zero] at hdet; exact zero_ne_one hdet
  let M2 := transvec (show (0 : Fin 3) ≠ 2 by decide) (M1 0 2 / M1 2 2) * M1
  have hM2 : (points K K).symm M2 ∈ C := hL (by decide) _ hM1
  have e2 : M2 0 0 = 0 ∧ M2 0 1 = M1 0 1 ∧ M2 0 2 = 0 ∧ M2 1 0 = M 1 0 ∧ M2 1 1 = 0 ∧
      M2 1 2 = 0 ∧ M2 2 0 = 0 ∧ M2 2 1 = 0 ∧ M2 2 2 = M1 2 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [M2, mul_apply, transvec_apply, e1.1, e1.2.2.2.2.1]
    · simp [M2, mul_apply, transvec_apply, e1.2.2.2.2.2.1]
    · simp [M2, mul_apply, transvec_apply, cancel_div K h22']
    · simp [M2, mul_apply, transvec_apply, e1.2.1]
    · simp [M2, mul_apply, transvec_apply, e1.2.2.1]
    · simp [M2, mul_apply, transvec_apply, e1.2.2.2.1]
    · simp [M2, mul_apply, transvec_apply, e1.2.2.2.2.1]
    · simp [M2, mul_apply, transvec_apply, e1.2.2.2.2.2.1]
    · simp [M2, mul_apply, transvec_apply]
  have hinv : (M1 0 1)⁻¹ * (M 1 0)⁻¹ * (M1 2 2)⁻¹ = 1 := by
    rw [← mul_inv, ← mul_inv, ← e1.2.1, hdet, inv_one]
  have hW : (points K K).symm (.mk (Matrix.diagonal ![(M1 0 1)⁻¹, (M 1 0)⁻¹, (M1 2 2)⁻¹])
      (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hinv) * M2) ∈ C := by
    rw [map_mul]; exact C.mul_mem (diag_left_mem K hBC _ _ _ hinv) hM2
  have heq : (Matrix.SpecialLinearGroup.mk (Matrix.diagonal ![(M1 0 1)⁻¹, (M 1 0)⁻¹, (M1 2 2)⁻¹])
      (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hinv)) * M2 = s1Mat K := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j; rw [mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [s1Mat, e2.1, e2.2.1, e2.2.2.1, e2.2.2.2.1, e2.2.2.2.2.1, e2.2.2.2.2.2.1,
        e2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2.2, h01', h10, h22']
  rwa [heq] at hW

theorem upper_borel [Infinite K] : (group K).Borel (upperSubgroup K) := by
  refine ⟨⟨upper_closed K, upper_connected K, upper_solvable K⟩, fun C hc hBC => ?_⟩
  apply le_antisymm _ hBC
  intro g hg
  by_contra hnot
  exfalso
  have h01 : ∀ x : K, transvecPt K (show (0 : Fin 3) ≠ 1 by decide) x ∈ C :=
    fun x => hBC (upper_transvec K (by decide) x)
  have h12 : ∀ x : K, transvecPt K (show (1 : Fin 3) ≠ 2 by decide) x ∈ C :=
    fun x => hBC (upper_transvec K (by decide) x)
  have h02 : ∀ x : K, transvecPt K (show (0 : Fin 3) ≠ 2 by decide) x ∈ C :=
    fun x => hBC (upper_transvec K (by decide) x)
  have hgm : (points K K).symm (points K K g) ∈ C := by rwa [MulEquiv.symm_apply_apply]
  by_cases h20 : points K K g 2 0 ≠ 0
  · rcases bruhat_case1 K hBC hgm h20 with hw | hw
    · exact not_solvable_of_pair K (show (0 : Fin 3) ≠ 2 by decide) h02
        (conj_perm_transvec K (by decide) (by decide) (fun x => by
          rw [w0Mat_inv]; apply Matrix.SpecialLinearGroup.ext; intro i j
          simp only [mul_apply]; fin_cases i <;> fin_cases j <;>
            simp [w0Mat, transvec_apply]) hw h02) hc.2.2
    · exact not_solvable_of_pair K (show (0 : Fin 3) ≠ 2 by decide) h02
        (conj_perm_transvec K (by decide) (by decide) (fun x => by
          rw [c1Mat_inv]; apply Matrix.SpecialLinearGroup.ext; intro i j
          simp only [mul_apply]; fin_cases i <;> fin_cases j <;>
            simp [c1Mat, c2Mat, transvec_apply]) hw h01) hc.2.2
  · push Not at h20
    by_cases h21 : points K K g 2 1 ≠ 0
    · rcases bruhat_case2 K hBC hgm h20 h21 with hw | hw
      · exact not_solvable_of_pair K (show (0 : Fin 3) ≠ 1 by decide) h01
          (conj_perm_transvec K (by decide) (by decide) (fun x => by
            rw [c2Mat_inv]; apply Matrix.SpecialLinearGroup.ext; intro i j
            simp only [mul_apply]; fin_cases i <;> fin_cases j <;>
              simp [c1Mat, c2Mat, transvec_apply]) hw h02) hc.2.2
      · exact not_solvable_of_pair K (show (1 : Fin 3) ≠ 2 by decide) h12
          (conj_perm_transvec K (by decide) (by decide) (fun x => by
            rw [s2Mat_inv]; apply Matrix.SpecialLinearGroup.ext; intro i j
            simp only [mul_apply]; fin_cases i <;> fin_cases j <;>
              simp [s2Mat, transvec_apply]) hw h12) hc.2.2
    · push Not at h21
      have h10 : points K K g 1 0 ≠ 0 := fun h => hnot ⟨h, h20, h21⟩
      have hw := bruhat_case3 K hBC hgm h20 h21 h10
      exact not_solvable_of_pair K (show (0 : Fin 3) ≠ 1 by decide) h01
        (conj_perm_transvec K (by decide) (by decide) (fun x => by
          rw [s1Mat_inv]; apply Matrix.SpecialLinearGroup.ext; intro i j
          simp only [mul_apply]; fin_cases i <;> fin_cases j <;>
            simp [s1Mat, transvec_apply]) hw h01) hc.2.2

theorem lower_eq_comap :
    lowerSubgroup K = (upperSubgroup K).comap (conjugate (w0Pt K)).point := by
  ext g
  rw [Subgroup.mem_comap]
  have hconj (i j : Fin 3) :
      points K K ((conjugate (w0Pt K)).point g) i j =
        (w0Mat K * points K K g * w0Mat K) i j := by
    rw [conjugate_point, map_mul, map_mul, map_inv]
    have hb : points K K (base K (w0Pt K)) = w0Mat K := by
      change points K K (w0Pt K) = w0Mat K
      exact MulEquiv.apply_symm_apply _ _
    rw [hb, w0Mat_inv]
  change (points K K g 0 1 = 0 ∧ points K K g 0 2 = 0 ∧ points K K g 1 2 = 0) ↔
    (points K K ((conjugate (w0Pt K)).point g) 1 0 = 0 ∧
     points K K ((conjugate (w0Pt K)).point g) 2 0 = 0 ∧
     points K K ((conjugate (w0Pt K)).point g) 2 1 = 0)
  rw [hconj, hconj, hconj]
  simp only [mul_apply, w0Mat]
  simp
  tauto

theorem lower_borel [Infinite K] : (group K).Borel (lowerSubgroup K) := by
  rw [lower_eq_comap]
  exact (upper_borel K).transport (w0Pt K)

abbrev stdFlag [Infinite K] : (group K).Flag where
  rank := 2
  T := stdTorus K
  maximal := stdTorus_maximal K
  plus := upperSubgroup K
  minus := lowerSubgroup K
  positive := upper_borel K
  negative := lower_borel K
  opposite := upper_inf_lower K

end
end CharTwo.SL3
