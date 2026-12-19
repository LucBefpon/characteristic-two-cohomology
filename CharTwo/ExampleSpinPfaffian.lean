import CharTwo.ExampleSpinPartitions
import CharTwo.DegreeTableD

/-!
# Perfect Matchings, Characteristic-2 Pfaffians, and Example 10.8 Case 2 (`D_{2m}`, `m ≥ 2`)

This module builds:
1. **General combinatorics of perfect matchings and Pfaffians (`PerfectMatching`, `pfaffian`):**
   * `PerfectMatching k`: fixed-point-free involutions on `Fin (2 * k)`.
   * `doubleFactorial`: `n!!`, with `card_perfectMatching`:
     `Fintype.card (PerfectMatching k) = doubleFactorial (2 * k - 1)`.
   * `matchingEdges`: the `k` unordered edges `(i, j)` (`i < j`, `f i = j`), with
     `matchingEdges_card` and `matchingEdges_inj`.
   * `conjMatching`: conjugation `Equiv.swap a b * f * Equiv.swap a b`, an involutive
     partner-swap operation on `PerfectMatching k` reused for the `B_n` cocycle proof.
   * `pfaffian`: the characteristic-2 Pfaffian `∑ f : PerfectMatching k, ∏ e ∈ matchingEdges f, M e.1 e.2`.
2. **Example 10.8, Case 2 (`D_{2m}`, `m ≥ 2`, spin weight `λ = ω_{2m}`):**
   * `typeD_isSimplyLaced` and `typeD_even_spin_isSelfDualMinuscule`.
   * `matchingToPartD`: canonical bijection `PerfectMatching m ≃ ↥(minPartSet (typeD (2 * m) _) ω_{2m})`.
   * `typeD_spin_partSet_card`: `(minPartSet ...).card = doubleFactorial (2 * m - 1)`.
   * `typeD_partPoly_eq_pfaffian`: equality of `partPoly`, `partPolyQB`, `partPolyBorel` with
     `pfaffian` of the `2m × 2m` alternating matrix `(c_{e_i + e_j})_{i ≠ j}`.
   * `typeD_pfaffian_cocycle`: `dQ`-cocycle on full `d_{2m}` and on `B₁⁻`, `U`-invariant,
     cascade evaluation `1`.
   * `typeD4_spin_explicit`: explicit `D₄` degree-2, 3-term Pfaffian `c_{01}c_{23} + c_{02}c_{13} + c_{03}c_{12}`
     on `B₁⁻` and on full `d₄`.
-/
namespace CharTwo.Spin
open CharTwo CharTwo.DegreeTable MvPolynomial
noncomputable section
set_option autoImplicit false

/-! ### Perfect matchings, double factorial, partner-swap involution, and Pfaffian -/

/-- Double factorial `n!!`: `0!! = 1`, `1!! = 1`, `(n + 2)!! = (n + 2) * n!!`. -/
def doubleFactorial : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (n + 2) * doubleFactorial n

/-- A perfect matching on `Fin (2 * k)`, represented as a fixed-point-free involution. -/
def PerfectMatching (k : ℕ) : Type :=
  {f : Equiv.Perm (Fin (2 * k)) // (∀ i, f (f i) = i) ∧ (∀ i, f i ≠ i)}

instance (k : ℕ) : Fintype (PerfectMatching k) := by
  unfold PerfectMatching; infer_instance

instance (k : ℕ) : DecidableEq (PerfectMatching k) := by
  unfold PerfectMatching; infer_instance

/-- The `k` ordered edges `(i, j)` (`i < j` and `f i = j`) of a perfect matching `f`. -/
def matchingEdges {k : ℕ} (f : PerfectMatching k) : Finset (Fin (2 * k) × Fin (2 * k)) :=
  (Finset.univ : Finset (Fin (2 * k) × Fin (2 * k))).filter (fun e => e.1 < e.2 ∧ f.val e.1 = e.2)

theorem mem_matchingEdges {k : ℕ} (f : PerfectMatching k) (e : Fin (2 * k) × Fin (2 * k)) :
    e ∈ matchingEdges f ↔ e.1 < e.2 ∧ f.val e.1 = e.2 := by
  simp [matchingEdges]

theorem matchingEdges_card {k : ℕ} (f : PerfectMatching k) :
    (matchingEdges f).card = k := by
  let L : Finset (Fin (2 * k)) := Finset.univ.filter (fun i => i < f.val i)
  let R : Finset (Fin (2 * k)) := Finset.univ.filter (fun i => f.val i < i)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro i hiL hiR
    have h1 := (Finset.mem_filter.mp hiL).2
    have h2 := (Finset.mem_filter.mp hiR).2
    exact lt_asymm h1 h2
  have hunion : L ∪ R = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, L, R]
    rcases lt_trichotomy i (f.val i) with h | h | h
    · exact Or.inl h
    · exact (f.property.2 i h.symm).elim
    · exact Or.inr h
  have hR_eq : R = L.image f.val := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, L, R]
    constructor
    · intro hj
      exact ⟨f.val j, by rw [f.property.1 j]; exact hj, f.property.1 j⟩
    · rintro ⟨i, hi, rfl⟩
      rwa [f.property.1 i]
  have hcard_eq : L.card = R.card := by
    rw [hR_eq, Finset.card_image_of_injective _ f.val.injective]
  have hsum : L.card + R.card = 2 * k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hLcard : L.card = k := by omega
  have hE_eq : matchingEdges f = L.image (fun i => (i, f.val i)) := by
    ext ⟨a, b⟩
    simp only [mem_matchingEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq, L]
    constructor
    · rintro ⟨hab, rfl⟩; exact ⟨a, hab, rfl, rfl⟩
    · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨hi, rfl⟩
  rw [hE_eq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hLcard]

theorem matchingEdges_inj {k : ℕ} {f₁ f₂ : PerfectMatching k}
    (h : matchingEdges f₁ = matchingEdges f₂) : f₁ = f₂ := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  rcases lt_trichotomy i (f₁.val i) with hlt | heq | hgt
  · have hm : (i, f₁.val i) ∈ matchingEdges f₂ :=
      h ▸ (mem_matchingEdges f₁ (i, f₁.val i)).mpr ⟨hlt, rfl⟩
    have h2 : f₂.val i = f₁.val i := ((mem_matchingEdges f₂ (i, f₁.val i)).mp hm).2
    exact h2.symm
  · exact (f₁.property.2 i heq.symm).elim
  · have hm : (f₁.val i, i) ∈ matchingEdges f₂ :=
      h ▸ (mem_matchingEdges f₁ (f₁.val i, i)).mpr ⟨hgt, f₁.property.1 i⟩
    have h2 : f₂.val (f₁.val i) = i := ((mem_matchingEdges f₂ (f₁.val i, i)).mp hm).2
    have h3 := congrArg f₂.val h2
    rw [f₂.property.1] at h3
    exact h3

/-- Every vertex `i : Fin (2 * k)` belongs to a unique edge of `matchingEdges f`. -/
theorem matchingEdges_vertex_unique {k : ℕ} (f : PerfectMatching k) (i : Fin (2 * k)) :
    ∃! e : Fin (2 * k) × Fin (2 * k), e ∈ matchingEdges f ∧ (e.1 = i ∨ e.2 = i) := by
  rcases lt_trichotomy i (f.val i) with hlt | heq | hgt
  · refine ⟨(i, f.val i), ⟨(mem_matchingEdges f (i, f.val i)).mpr ⟨hlt, rfl⟩, Or.inl rfl⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨hm, h1 | h2⟩
    · dsimp only at h1; subst h1
      have hf : f.val a = b := ((mem_matchingEdges f (a, b)).mp hm).2
      exact Prod.ext rfl hf.symm
    · dsimp only at h2; subst h2
      obtain ⟨hab, hf⟩ := (mem_matchingEdges f (a, b)).mp hm
      dsimp only at hab hf
      have ha : a = f.val b := by rw [← hf, f.property.1]
      exact (lt_asymm hlt (ha ▸ hab)).elim
  · exact (f.property.2 i heq.symm).elim
  · refine ⟨(f.val i, i), ⟨(mem_matchingEdges f (f.val i, i)).mpr ⟨hgt, f.property.1 i⟩, Or.inr rfl⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨hm, h1 | h2⟩
    · dsimp only at h1; subst h1
      obtain ⟨hab, hf⟩ := (mem_matchingEdges f (a, b)).mp hm
      dsimp only at hab hf
      exact (lt_asymm hgt (hf ▸ hab)).elim
    · dsimp only at h2; subst h2
      have hf : f.val a = b := ((mem_matchingEdges f (a, b)).mp hm).2
      have ha : a = f.val b := by rw [← hf, f.property.1]
      exact Prod.ext ha rfl

/-- The number of perfect matchings on `2k` vertices is `(2k - 1)!!`. -/
theorem card_perfectMatching (k : ℕ) :
    Fintype.card (PerfectMatching k) = doubleFactorial (2 * k - 1) := by
  induction k with
  | zero =>
    have hcard1 : Fintype.card (PerfectMatching 0) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨1, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun f => ?_⟩
      apply Subtype.ext; ext i; exact Fin.elim0 i
    rw [hcard1]; rfl
  | succ k ih =>
    let z : Fin (2 * (k + 1)) := ⟨0, by omega⟩
    let Partner := {j : Fin (2 * (k + 1)) // j ≠ z}
    have hcardP : Fintype.card Partner = 2 * k + 1 := by
      have : Fintype.card {j : Fin (2 * (k + 1)) // j ≠ z} = Fintype.card (Fin (2 * (k + 1))) - 1 :=
        Fintype.card_subtype_compl (fun j => j = z) ▸ by simp
      rw [this, Fintype.card_fin]; omega
    -- Partition PerfectMatching (k + 1) by the partner of 0
    have hfib_equiv : PerfectMatching (k + 1) ≃ Σ j : Partner, {f : PerfectMatching (k + 1) // f.val z = j.val} :=
      { toFun := fun f => ⟨⟨f.val z, f.property.2 z⟩, ⟨f, rfl⟩⟩
        invFun := fun p => p.2.val
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨j, hj⟩, ⟨f, hf⟩⟩ => by
          cases hf; rfl }
    have hfib_card : ∀ j : Partner, Fintype.card {f : PerfectMatching (k + 1) // f.val z = j.val} =
        Fintype.card (PerfectMatching k) := by
      intro ⟨j, hj⟩
      let Rest := {x : Fin (2 * (k + 1)) // x ≠ z ∧ x ≠ j}
      have hcardR : Fintype.card Rest = 2 * k := by
        have hs : (Finset.univ.filter (fun x : Fin (2 * (k + 1)) => x ≠ z ∧ x ≠ j)) =
            (Finset.univ : Finset (Fin (2 * (k + 1)))) \ {z, j} := by
          ext x; simp [and_comm, ne_comm]
        rw [Fintype.card_subtype, hs, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin, Finset.card_pair hj.symm]
        omega
      let eR : Fin (2 * k) ≃ Rest := (Fintype.equivFinOfCardEq hcardR).symm
      -- Equivalence between fiber over j and PerfectMatching k
      let toRest : {f : PerfectMatching (k + 1) // f.val z = j} → PerfectMatching k := fun ⟨f, hfz⟩ =>
        let rPerm : Equiv.Perm Rest :=
          { toFun := fun ⟨x, hxz, hxj⟩ => ⟨f.val x,
              fun h1 => hxj (by rw [← hfz, ← h1, f.property.1]),
              fun h2 => hxz (f.val.injective (h2.trans hfz.symm))⟩
            invFun := fun ⟨x, hxz, hxj⟩ => ⟨f.val x,
              fun h1 => hxj (by rw [← hfz, ← h1, f.property.1]),
              fun h2 => hxz (f.val.injective (h2.trans hfz.symm))⟩
            left_inv := fun ⟨x, _, _⟩ => Subtype.ext (f.property.1 x)
            right_inv := fun ⟨x, _, _⟩ => Subtype.ext (f.property.1 x) }
        ⟨eR.trans (rPerm.trans eR.symm),
          fun i => by
            simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
            have hrr : rPerm (rPerm (eR i)) = eR i := Subtype.ext (f.property.1 (eR i).val)
            rw [hrr, Equiv.symm_apply_apply],
          fun i h => f.property.2 (eR i).val (by
            have := congrArg (fun a => (eR a).val) h
            simpa [rPerm] using this)⟩
      let fnOf : PerfectMatching k → Fin (2 * (k + 1)) → Fin (2 * (k + 1)) := fun g x =>
        if hx : x = z then j
        else if hxj : x = j then z
        else (eR (g.val (eR.symm ⟨x, hx, hxj⟩))).val
      let fromRest : PerfectMatching k → {f : PerfectMatching (k + 1) // f.val z = j} := fun g =>
        have hfn_inv : ∀ x, fnOf g (fnOf g x) = x := by
          intro x
          by_cases hx : x = z
          · subst hx
            have h1 : fnOf g z = j := dite_eq_left rfl
            rw [h1]
            change (if h : j = z then j else if h2 : j = j then z else _) = z
            rw [dite_eq_right hj, dite_eq_left rfl]
          · by_cases hxj : x = j
            · rw [hxj]
              have h1 : fnOf g j = z := by
                change (if h : j = z then j else if h2 : j = j then z else _) = z
                rw [dite_eq_right hj, dite_eq_left rfl]
              rw [h1]
              exact dite_eq_left rfl
            · have h1 : fnOf g x = (eR (g.val (eR.symm ⟨x, hx, hxj⟩))).val := by
                change (if h : x = z then j else if h2 : x = j then z else _) = _
                rw [dite_eq_right hx, dite_eq_right hxj]
              rw [h1]
              set r : Rest := eR (g.val (eR.symm ⟨x, hx, hxj⟩)) with hr_def
              change (if h : r.val = z then j else if h2 : r.val = j then z else _) = x
              rw [dite_eq_right r.property.1, dite_eq_right r.property.2]
              have hr_sub : (⟨r.val, r.property.1, r.property.2⟩ : Rest) = r := rfl
              rw [hr_sub, hr_def, Equiv.symm_apply_apply, g.property.1, Equiv.apply_symm_apply]
        have hfn_ne : ∀ x, fnOf g x ≠ x := by
          intro x
          by_cases hx : x = z
          · subst hx; rw [show fnOf g z = j from dite_eq_left rfl]; exact hj
          · by_cases hxj : x = j
            · rw [hxj]
              have : fnOf g j = z := by
                change (if h : j = z then j else if h2 : j = j then z else _) = z
                rw [dite_eq_right hj, dite_eq_left rfl]
              rw [this]; exact hj.symm
            · have : fnOf g x = (eR (g.val (eR.symm ⟨x, hx, hxj⟩))).val := by
                change (if h : x = z then j else if h2 : x = j then z else _) = _
                rw [dite_eq_right hx, dite_eq_right hxj]
              rw [this]
              intro hEq
              have hR : eR (g.val (eR.symm ⟨x, hx, hxj⟩)) = ⟨x, hx, hxj⟩ := Subtype.ext hEq
              have hG : g.val (eR.symm ⟨x, hx, hxj⟩) = eR.symm ⟨x, hx, hxj⟩ := by
                have := congrArg eR.symm hR; rwa [Equiv.symm_apply_apply] at this
              exact g.property.2 _ hG
        let perm : Equiv.Perm (Fin (2 * (k + 1))) :=
          { toFun := fnOf g, invFun := fnOf g, left_inv := hfn_inv, right_inv := hfn_inv }
        ⟨⟨perm, hfn_inv, hfn_ne⟩, show fnOf g z = j from dite_eq_left rfl⟩
      have heq : {f : PerfectMatching (k + 1) // f.val z = j} ≃ PerfectMatching k :=
        { toFun := toRest
          invFun := fromRest
          left_inv := fun ⟨f, hfz⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
            change fnOf (toRest ⟨f, hfz⟩) x = f.val x
            dsimp only [fnOf]
            by_cases hx : x = z
            · subst hx; rw [dite_eq_left rfl, hfz]
            · by_cases hxj : x = j
              · rw [hxj, dite_eq_right hj, dite_eq_left rfl, ← hfz, f.property.1]
              · rw [dite_eq_right hx, dite_eq_right hxj]
                simp [toRest]
          right_inv := fun g => by
            apply Subtype.ext; apply Equiv.ext; intro i
            apply eR.injective
            apply Subtype.ext
            have h1 : (eR ((toRest (fromRest g)).val i)).val = fnOf g (eR i).val := by
              have h2 : (toRest (fromRest g)).val i = eR.symm ⟨fnOf g (eR i).val, _⟩ := rfl
              rw [h2, Equiv.apply_symm_apply]
            rw [h1]
            dsimp only [fnOf]
            rw [dite_eq_right (eR i).property.1, dite_eq_right (eR i).property.2]
            have hsub : (⟨(eR i).val, (eR i).property.1, (eR i).property.2⟩ : Rest) = eR i := rfl
            rw [hsub, Equiv.symm_apply_apply] }
      exact Fintype.card_congr heq
    rw [Fintype.card_congr hfib_equiv, Fintype.card_sigma]
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, hcardP, smul_eq_mul, ih]
    cases k with
    | zero => rfl
    | succ m =>
      have h1 : 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 := by omega
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h1, h2, doubleFactorial]
      ring

/-- **Partner-Swap Involution on Perfect Matchings (`conjMatching`):**
Conjugating a perfect matching `f` by `Equiv.swap a b` yields a perfect matching that swaps
the edges `{a, f a}, {b, f b}` into `{a, f b}, {b, f a}` (when `a ≠ b` and `f a ≠ b`)
and fixes all other edges. Applying `conjMatching` twice with the same `(a, b)` restores `f`. -/
def conjMatching {k : ℕ} (f : PerfectMatching k) (a b : Fin (2 * k)) : PerfectMatching k :=
  ⟨Equiv.swap a b * f.val * Equiv.swap a b,
    fun i => by
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self, f.property.1],
    fun i h => by
      simp only [Equiv.Perm.mul_apply] at h
      have h1 := congrArg (Equiv.swap a b) h
      simp only [Equiv.swap_apply_self] at h1
      exact f.property.2 (Equiv.swap a b i) h1⟩

theorem conjMatching_invol {k : ℕ} (f : PerfectMatching k) (a b : Fin (2 * k)) :
    conjMatching (conjMatching f a b) a b = f := by
  apply Subtype.ext
  ext i
  simp [conjMatching]

theorem conjMatching_apply_left {k : ℕ} (f : PerfectMatching k) {a b : Fin (2 * k)}
    (_hab : a ≠ b) (hfab : f.val a ≠ b) :
    (conjMatching f a b).val a = f.val b := by
  simp only [conjMatching, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have h1 : f.val b ≠ a := fun h => hfab (by rw [← h, f.property.1])
  have h2 : f.val b ≠ b := f.property.2 b
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

theorem conjMatching_apply_right {k : ℕ} (f : PerfectMatching k) {a b : Fin (2 * k)}
    (_hab : a ≠ b) (hfab : f.val a ≠ b) :
    (conjMatching f a b).val b = f.val a := by
  simp only [conjMatching, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  exact Equiv.swap_apply_of_ne_of_ne (f.property.2 a) hfab

theorem conjMatching_apply_partner_left {k : ℕ} (f : PerfectMatching k) {a b : Fin (2 * k)}
    (hfab : f.val a ≠ b) :
    (conjMatching f a b).val (f.val a) = b := by
  simp only [conjMatching, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (f.property.2 a) hfab, f.property.1, Equiv.swap_apply_left]

theorem conjMatching_apply_partner_right {k : ℕ} (f : PerfectMatching k) {a b : Fin (2 * k)}
    (hfab : f.val a ≠ b) :
    (conjMatching f a b).val (f.val b) = a := by
  simp only [conjMatching, Equiv.Perm.mul_apply]
  have h1 : f.val b ≠ a := fun h => hfab (by rw [← h, f.property.1])
  rw [Equiv.swap_apply_of_ne_of_ne h1 (f.property.2 b), f.property.1, Equiv.swap_apply_right]

theorem conjMatching_apply_other {k : ℕ} (f : PerfectMatching k) {a b x : Fin (2 * k)}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxfa : x ≠ f.val a) (hxfb : x ≠ f.val b) :
    (conjMatching f a b).val x = f.val x := by
  simp only [conjMatching, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have h1 : f.val x ≠ a := fun h => hxfa (by rw [← h, f.property.1])
  have h2 : f.val x ≠ b := fun h => hxfb (by rw [← h, f.property.1])
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

theorem conjMatching_ne {k : ℕ} (f : PerfectMatching k) {a b : Fin (2 * k)}
    (hab : a ≠ b) (hfab : f.val a ≠ b) :
    conjMatching f a b ≠ f := by
  intro h
  have h1 := congrArg (fun m : PerfectMatching k => m.val a) h
  rw [conjMatching_apply_left f hab hfab] at h1
  exact hab (f.val.injective h1).symm

/-- **Characteristic-2 Pfaffian** of a `2k × 2k` matrix `M`:
`pfaffian M = ∑ f : PerfectMatching k, ∏ e ∈ matchingEdges f, M e.1 e.2`. -/
def pfaffian {R : Type} [CommRing R] {k : ℕ} (M : Matrix (Fin (2 * k)) (Fin (2 * k)) R) : R :=
  ∑ f : PerfectMatching k, ∏ e ∈ matchingEdges f, M e.1 e.2

/-! ### Example 10.8, Case 2: Simply Connected `D_{2m}` (`m ≥ 2`, `λ = ω_{2m}`) -/

/-- `typeD n hn` is simply laced for every `n ≥ 3`. -/
theorem typeD_isSimplyLaced (n : ℕ) (hn : 3 ≤ n) : IsSimplyLaced (typeD n hn) where
  sym_one _ := rfl
  coroot_eq _ _ := rfl

private theorem wtPair_unitVec_leftD {n : ℕ} (i : Fin n) (y : Fin n → ℤ) :
    wtPair (unitVec i) y = y i := by
  unfold wtPair unitVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The spin weight `ω_{2m}` (`index 2 * m - 1`) in `typeD (2 * m)` (`m ≥ 2`). -/
def spinWeightD (m : ℕ) (hm : 2 ≤ m) : Fin (2 * m) → ℤ :=
  unitVec ⟨2 * m - 1, by omega⟩

/-- `ω_{2m}` is self-dual and minuscule in `typeD (2 * m)` for every `m ≥ 2`. -/
theorem typeD_even_spin_isSelfDualMinuscule (m : ℕ) (hm : 2 ≤ m) :
    IsSelfDualMinuscule (typeD (2 * m) (by omega)) (spinWeightD m hm) where
  nonneg i := by
    unfold spinWeightD unitVec; split_ifs <;> omega
  selfDual i := by
    have hopp := (typeD_opp (2 * m) (by omega)).2.1 ⟨m, by ring⟩ i
    rw [hopp]
  minuscule β hβ := by
    change wtPair (spinWeightD m hm) β = 0 ∨ wtPair (spinWeightD m hm) β = 1
    rw [spinWeightD, wtPair_unitVec_leftD]
    rcases (mem_posRootsD (2 * m) β).mp hβ with ⟨a, b, hab, hbn, rfl⟩ | ⟨a, b, hab, hbn, rfl⟩
    · left; unfold rootMinusD; exact ite_eq_right (by dsimp; omega)
    · right; unfold rootPlusD; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Linearity of `vecD` over finite sums. -/
private theorem vecD_sum (n : ℕ) {ι : Type} (S : Finset ι) (f : ι → Fin n → ℤ) (k : Fin n) :
    vecD n (∑ x ∈ S, f x) k = ∑ x ∈ S, vecD n (f x) k := by
  unfold vecD
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The positive root `e_i + e_j` of `D_{2m}` for any `i ≠ j` (symmetric in `i, j`). -/
def plusRootD (m : ℕ) (hm : 2 ≤ m) (i j : Fin (2 * m)) (hij : i ≠ j) :
    ↥(typeD (2 * m) (by omega)).posRoots :=
  ⟨rootPlusD (2 * m) (min i.val j.val) (max i.val j.val),
    (mem_posRootsD (2 * m) _).mpr (Or.inr ⟨min i.val j.val, max i.val j.val, by
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega, by omega, rfl⟩)⟩

theorem vecD_plusRootD (m : ℕ) (hm : 2 ≤ m) {i j : Fin (2 * m)} (hij : i ≠ j) (k : Fin (2 * m)) :
    vecD (2 * m) (plusRootD m hm i j hij).val k =
      (if k.val = i.val then 1 else 0) + (if k.val = j.val then 1 else 0) := by
  unfold plusRootD
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rw [vecD_rootPlusD (by omega) (by omega) (by omega) k]
  by_cases hlt : i.val < j.val
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
  · have hgt : j.val < i.val := by omega
    rw [min_eq_right hgt.le, max_eq_left hgt.le, add_comm]

theorem plusRootD_eq_iff (m : ℕ) (hm : 2 ≤ m) {i₁ j₁ i₂ j₂ : Fin (2 * m)}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (h1lt : i₁ < j₁) (h2lt : i₂ < j₂) :
    plusRootD m hm i₁ j₁ h₁ = plusRootD m hm i₂ j₂ h₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    have hv := fun k => congrFun (congrArg (fun β : ↥(typeD (2 * m) (by omega)).posRoots => vecD (2 * m) β.val) h) k
    have hi := hv i₁
    have hj := hv j₁
    rw [vecD_plusRootD m hm h₁ i₁, vecD_plusRootD m hm h₂ i₁] at hi
    rw [vecD_plusRootD m hm h₁ j₁, vecD_plusRootD m hm h₂ j₁] at hj
    have hne1 : i₁.val ≠ j₁.val := fun h => h₁ (Fin.ext h)
    have hlt1 : i₁.val < j₁.val := h1lt
    have hlt2 : i₂.val < j₂.val := h2lt
    split_ifs at hi hj <;> exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `cascadeSupport` for `ω_{2m}` in `D_{2m}` consists of the `m` roots `e_{2j} + e_{2j+1}`. -/
private theorem typeD_spin_cascadeSupport_eq (m : ℕ) (hm : 2 ≤ m) :
    cascadeSupport (typeD (2 * m) (by omega)) (spinWeightD m hm) =
      (Finset.range m).image (fun j => rootPlusD (2 * m) (2 * j) (2 * j + 1)) := by
  ext x
  simp only [cascadeSupport, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hcas, hpair⟩
    have hcas' : x ∈ cascadeD (2 * m) := hcas
    unfold cascadeD at hcas'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hcas'
    rcases hcas' with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact ⟨j, by omega, rfl⟩
    · exfalso
      change wtPair (spinWeightD m hm) (rootMinusD (2 * m) (2 * j) (2 * j + 1)) = 1 at hpair
      rw [spinWeightD, wtPair_unitVec_leftD] at hpair
      unfold rootMinusD at hpair; dsimp only at hpair
      rw [ite_eq_right (by omega)] at hpair; omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, ?_⟩
    · show rootPlusD (2 * m) (2 * j) (2 * j + 1) ∈ cascadeD (2 * m)
      unfold cascadeD
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
    · change wtPair (spinWeightD m hm) (rootPlusD (2 * m) (2 * j) (2 * j + 1)) = 1
      rw [spinWeightD, wtPair_unitVec_leftD]; unfold rootPlusD; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem typeD_spin_cascadeSupport_card (m : ℕ) (hm : 2 ≤ m) :
    (cascadeSupport (typeD (2 * m) (by omega)) (spinWeightD m hm)).card = m := by
  rw [typeD_spin_cascadeSupport_eq m hm, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ h
  simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  have hv := congrFun (congrArg (vecD (2 * m)) h) ⟨2 * j₁, by omega⟩
  rw [vecD_rootPlusD (by omega) (by omega) (by omega),
    vecD_rootPlusD (by omega) (by omega) (by omega)] at hv
  dsimp only at hv; split_ifs at hv <;> omega

/-- Ambient `ℤ^{2m}` coordinates of `twoLamVec (typeD (2*m)) ω_{2m}` are all `1`
(`2ω_{2m} = e_0 + … + e_{2m-1}`). -/
theorem vecD_twoLamVec_spin (m : ℕ) (hm : 2 ≤ m) (k : Fin (2 * m)) :
    vecD (2 * m) (twoLamVec (typeD (2 * m) (by omega)) (spinWeightD m hm)) k = 1 := by
  have hinj : Set.InjOn (fun j => rootPlusD (2 * m) (2 * j) (2 * j + 1))
      (Finset.range m : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hv := congrFun (congrArg (vecD (2 * m)) h) ⟨2 * j₁, by omega⟩
    rw [vecD_rootPlusD (by omega) (by omega) (by omega),
      vecD_rootPlusD (by omega) (by omega) (by omega)] at hv
    dsimp only at hv; split_ifs at hv <;> omega
  rw [simplyLaced_twoLamVec_eq_sum_support (typeD_even_spin_isSelfDualMinuscule m hm)]
  rw [vecD_sum, typeD_spin_cascadeSupport_eq m hm, Finset.sum_image hinj]
  have hk_lt := k.isLt
  rw [Finset.sum_eq_single (k.val / 2)]
  · rw [vecD_rootPlusD (by omega) (by omega) (by omega) k]
    split_ifs <;> omega
  · intro j hj hne
    rw [Finset.mem_range] at hj
    rw [vecD_rootPlusD (by omega) (by omega) (by omega) k]
    split_ifs <;> omega
  · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim

/-- The `m`-element root set in `D_{2m}` corresponding to a perfect matching `f`. -/
def matchingSetD (m : ℕ) (hm : 2 ≤ m) (f : PerfectMatching m) :
    Finset ↥(typeD (2 * m) (by omega)).posRoots :=
  (matchingEdges f).attach.image (fun e =>
    plusRootD m hm e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1))

theorem matchingSetD_mem (m : ℕ) (hm : 2 ≤ m) (f : PerfectMatching m) :
    matchingSetD m hm f ∈ minPartSet (typeD (2 * m) _) (spinWeightD m hm) := by
  have hinj : Function.Injective (fun e : ↥(matchingEdges f) =>
      plusRootD m hm e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)) := by
    intro e₁ e₂ h
    have h1 := ((mem_matchingEdges f e₁.val).mp e₁.property).1
    have h2 := ((mem_matchingEdges f e₂.val).mp e₂.property).1
    obtain ⟨ha, hb⟩ := (plusRootD_eq_iff m hm (ne_of_lt h1) (ne_of_lt h2) h1 h2).mp h
    exact Subtype.ext (Prod.ext ha hb)
  rw [minPartSet, partSet, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [matchingSetD, Finset.card_image_of_injective _ hinj, Finset.card_attach,
      matchingEdges_card f, typeD_spin_cascadeSupport_card m hm]
  · apply vecD_injective (by omega)
    funext k
    rw [vecD_sum, vecD_twoLamVec_spin m hm k, matchingSetD,
      Finset.sum_image (fun _ _ _ _ h => hinj h)]
    obtain ⟨e₀, ⟨he₀, hk₀⟩, huniq⟩ := matchingEdges_vertex_unique f k
    rw [Finset.sum_eq_single ⟨e₀, he₀⟩]
    · rw [vecD_plusRootD m hm]
      have hne : e₀.1.val ≠ e₀.2.val := fun h =>
        ne_of_lt ((mem_matchingEdges f e₀).mp he₀).1 (Fin.ext h)
      rcases hk₀ with h1 | h2
      · rw [congrArg Fin.val h1.symm, ite_eq_left rfl, ite_eq_right hne, add_zero]
      · rw [congrArg Fin.val h2.symm, ite_eq_right hne.symm, ite_eq_left rfl, zero_add]
    · intro e _ hne
      rw [vecD_plusRootD m hm]
      have hnot : ¬ (e.val.1 = k ∨ e.val.2 = k) := fun hk => hne (Subtype.ext (huniq e.val ⟨e.property, hk⟩))
      have h1 : k.val ≠ e.val.1.val := fun h => hnot (Or.inl (Fin.ext h.symm))
      have h2 : k.val ≠ e.val.2.val := fun h => hnot (Or.inr (Fin.ext h.symm))
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    · intro h; exact (h (Finset.mem_attach _ _)).elim

/-- **Canonical Bijection for Simply Connected `D_{2m}` (`degrees.tex` L415–419):**
For every `m ≥ 2`, the partition sets of `2ω_{2m}` into `m` positive roots of `D_{2m}`
biject canonically with `PerfectMatching m`. -/
def matchingToPartD (m : ℕ) (hm : 2 ≤ m) :
    PerfectMatching m ≃ ↥(minPartSet (typeD (2 * m) (by omega)) (spinWeightD m hm)) :=
  Equiv.ofBijective (fun f => ⟨matchingSetD m hm f, matchingSetD_mem m hm f⟩) ⟨
    by
      intro f₁ f₂ h
      have hS : matchingSetD m hm f₁ = matchingSetD m hm f₂ := congrArg Subtype.val h
      apply matchingEdges_inj
      ext e
      constructor
      · intro he
        have hmem : plusRootD m hm e.1 e.2 (ne_of_lt ((mem_matchingEdges f₁ e).mp he).1) ∈ matchingSetD m hm f₂ := by
          rw [← hS]; exact Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨e, he⟩)
        obtain ⟨⟨e', he'⟩, _, hEq⟩ := Finset.mem_image.mp hmem
        have h1 := ((mem_matchingEdges f₁ e).mp he).1
        have h2 := ((mem_matchingEdges f₂ e').mp he').1
        obtain ⟨ha, hb⟩ := (plusRootD_eq_iff m hm (ne_of_lt h2) (ne_of_lt h1) h2 h1).mp hEq
        have : e' = e := Prod.ext ha hb
        exact this ▸ he'
      · intro he
        have hmem : plusRootD m hm e.1 e.2 (ne_of_lt ((mem_matchingEdges f₂ e).mp he).1) ∈ matchingSetD m hm f₁ := by
          rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨e, he⟩)
        obtain ⟨⟨e', he'⟩, _, hEq⟩ := Finset.mem_image.mp hmem
        have h1 := ((mem_matchingEdges f₁ e').mp he').1
        have h2 := ((mem_matchingEdges f₂ e).mp he).1
        obtain ⟨ha, hb⟩ := (plusRootD_eq_iff m hm (ne_of_lt h1) (ne_of_lt h2) h1 h2).mp hEq
        have : e' = e := Prod.ext ha hb
        exact this ▸ he',
    by
      rintro ⟨S, hS⟩
      have hsl := typeD_isSimplyLaced (2 * m) (by omega)
      have hmin := typeD_even_spin_isSelfDualMinuscule m hm
      obtain ⟨hScard, hSsum, hSpair, _⟩ := simplyLaced_part_props hsl hmin hS
      rw [typeD_spin_cascadeSupport_card m hm] at hScard
      -- Every β ∈ S is of the form e_a + e_b with a < b
      have hplus : ∀ β ∈ S, ∃ i j : Fin (2 * m), ∃ hij : i < j, β = plusRootD m hm i j (ne_of_lt hij) := by
        intro β hβ
        have hp := hSpair β hβ
        change wtPair (spinWeightD m hm) β.val = 1 at hp
        rw [spinWeightD, wtPair_unitVec_leftD] at hp
        rcases (mem_posRootsD (2 * m) β.val).mp β.property with ⟨a, b, hab, hbn, hval⟩ | ⟨a, b, hab, hbn, hval⟩
        · exfalso; rw [hval] at hp; unfold rootMinusD at hp; dsimp only at hp
          rw [ite_eq_right (by omega)] at hp; omega
        · refine ⟨⟨a, by omega⟩, ⟨b, hbn⟩, hab, Subtype.ext ?_⟩
          rw [hval]; unfold plusRootD; dsimp only
          rw [min_eq_left hab.le, max_eq_right hab.le]
      -- Each k ∈ Fin (2*m) belongs to a unique β ∈ S (since ∑_{β ∈ S} vecD β k = 1 and each term is 0 or 1)
      have huniq_k : ∀ k : Fin (2 * m), ∃! j : Fin (2 * m), ∃ hkj : k ≠ j, plusRootD m hm k j hkj ∈ S := by
        intro k
        have hvec := congrFun (congrArg (vecD (2 * m)) hSsum) k
        rw [vecD_sum, vecD_twoLamVec_spin m hm k] at hvec
        have hterm : ∀ β ∈ S, vecD (2 * m) β.val k = if vecD (2 * m) β.val k = 1 then 1 else 0 := by
          intro β hβ
          obtain ⟨i, j, hij, rfl⟩ := hplus β hβ
          rw [vecD_plusRootD m hm]
          have hne : i.val ≠ j.val := fun h => ne_of_lt hij (Fin.ext h)
          split_ifs <;> omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole] at hvec
        have hcard1 : (S.filter (fun β => vecD (2 * m) β.val k = 1)).card = 1 := by omega
        obtain ⟨β₀, hβ₀eq⟩ := Finset.card_eq_one.mp hcard1
        have hβ₀f : β₀ ∈ S.filter (fun β => vecD (2 * m) β.val k = 1) := by
          rw [hβ₀eq]; exact Finset.mem_singleton_self β₀
        obtain ⟨hβ₀S, hβ₀v⟩ := Finset.mem_filter.mp hβ₀f
        obtain ⟨i, j, hij, hβ₀p⟩ := hplus β₀ hβ₀S
        rw [hβ₀p, vecD_plusRootD m hm] at hβ₀v
        have hne : i.val ≠ j.val := fun h => ne_of_lt hij (Fin.ext h)
        have hki_or_kj : k = i ∨ k = j := by
          by_cases h1 : k.val = i.val
          · exact Or.inl (Fin.ext h1)
          · by_cases h2 : k.val = j.val
            · exact Or.inr (Fin.ext h2)
            · rw [ite_eq_right h1, ite_eq_right h2] at hβ₀v; omega
        have hsym : ∀ (u v : Fin (2 * m)) (huv : u ≠ v),
            plusRootD m hm u v huv = plusRootD m hm v u huv.symm := fun u v huv => by
          apply Subtype.ext; unfold plusRootD; dsimp only; rw [min_comm, max_comm]
        obtain ⟨partner, hkp, hmem_p⟩ : ∃ p : Fin (2 * m), ∃ hkp : k ≠ p, plusRootD m hm k p hkp ∈ S := by
          rcases hki_or_kj with rfl | rfl
          · exact ⟨j, ne_of_lt hij, hβ₀p ▸ hβ₀S⟩
          · exact ⟨i, (ne_of_lt hij).symm, (hsym k i (ne_of_lt hij).symm ▸ hβ₀p) ▸ hβ₀S⟩
        refine ⟨partner, ⟨hkp, hmem_p⟩, fun p' ⟨hkp', hmem_p'⟩ => ?_⟩
        have hf1 : plusRootD m hm k partner hkp ∈ S.filter (fun β => vecD (2 * m) β.val k = 1) := by
          refine Finset.mem_filter.mpr ⟨hmem_p, ?_⟩
          rw [vecD_plusRootD m hm, ite_eq_left rfl,
            ite_eq_right (fun h => hkp (Fin.ext h)), add_zero]
        have hf2 : plusRootD m hm k p' hkp' ∈ S.filter (fun β => vecD (2 * m) β.val k = 1) := by
          refine Finset.mem_filter.mpr ⟨hmem_p', ?_⟩
          rw [vecD_plusRootD m hm, ite_eq_left rfl,
            ite_eq_right (fun h => hkp' (Fin.ext h)), add_zero]
        rw [hβ₀eq, Finset.mem_singleton] at hf1 hf2
        have heq_r : plusRootD m hm k p' hkp' = plusRootD m hm k partner hkp := hf2.trans hf1.symm
        have hv := congrFun (congrArg (fun β : ↥(typeD (2 * m) (by omega)).posRoots => vecD (2 * m) β.val) heq_r) p'
        rw [vecD_plusRootD m hm, vecD_plusRootD m hm] at hv
        have hne' : p'.val ≠ k.val := fun h => hkp' (Fin.ext h.symm)
        split_ifs at hv <;> exact Fin.ext (by omega)
      let fn : Fin (2 * m) → Fin (2 * m) := fun k => (huniq_k k).choose
      have hfn_ne : ∀ k, fn k ≠ k := fun k => (huniq_k k).choose_spec.1.choose.symm
      have hfn_mem : ∀ k, plusRootD m hm k (fn k) (hfn_ne k).symm ∈ S :=
        fun k => (huniq_k k).choose_spec.1.choose_spec
      have hfn_inv : ∀ k, fn (fn k) = k := by
        intro k
        have hsym : plusRootD m hm (fn k) k (hfn_ne k) = plusRootD m hm k (fn k) (hfn_ne k).symm := by
          apply Subtype.ext; unfold plusRootD; dsimp only; rw [min_comm, max_comm]
        have hmem' : plusRootD m hm (fn k) k (hfn_ne k) ∈ S := hsym ▸ hfn_mem k
        exact ((huniq_k (fn k)).choose_spec.2 k ⟨hfn_ne k, hmem'⟩).symm
      let f : PerfectMatching m :=
        ⟨{ toFun := fn, invFun := fn, left_inv := hfn_inv, right_inv := hfn_inv }, hfn_inv, hfn_ne⟩
      refine ⟨f, Subtype.ext ?_⟩
      change matchingSetD m hm f = S
      have hsub : matchingSetD m hm f ⊆ S := by
        intro β hβ
        obtain ⟨⟨⟨a, b⟩, hab⟩, _, rfl⟩ := Finset.mem_image.mp hβ
        obtain ⟨_, hfab⟩ := (mem_matchingEdges f (a, b)).mp hab
        change fn a = b at hfab
        subst hfab
        exact hfn_mem a
      have hcard_eq : (matchingSetD m hm f).card = S.card := by
        have hcardM := (simplyLaced_part_props hsl hmin (matchingSetD_mem m hm f)).1
        rw [typeD_spin_cascadeSupport_card m hm] at hcardM
        rw [hcardM, hScard]
      exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge⟩

/-- Cardinality of the partition set for simply connected `D_{2m}` (`λ = ω_{2m}`) is `(2m - 1)!!`. -/
theorem typeD_spin_partSet_card (m : ℕ) (hm : 2 ≤ m) :
    (minPartSet (typeD (2 * m) (by omega)) (spinWeightD m hm)).card =
      doubleFactorial (2 * m - 1) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (matchingToPartD m hm), card_perfectMatching]

/-- The `2m × 2m` alternating matrix of coordinates `(c_{e_i + e_j})_{i ≠ j}` in `Sym(d_{2m}^*)`. -/
def pfaffianMatrixD (K : Type) [Field K] (m : ℕ) (hm : 2 ≤ m) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) (MvPolynomial (ChevIdx (typeD (2 * m) (by omega))) K) :=
  fun i j => if hij : i ≠ j then negVar (typeD (2 * m) (by omega)) K (plusRootD m hm i j hij) else 0

/-- The `2m × 2m` alternating matrix of coordinates in `Q_B`. -/
def pfaffianMatrixDQB (K : Type) [Field K] (m : ℕ) (hm : 2 ≤ m) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) (MvPolynomial ↥(typeD (2 * m) (by omega)).posRoots K) :=
  fun i j => if hij : i ≠ j then X (plusRootD m hm i j hij) else 0

/-- The `2m × 2m` alternating matrix of coordinates on `B₁⁻`. -/
def pfaffianMatrixDBorel (K : Type) [Field K] (m : ℕ) (hm : 2 ≤ m) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) (MvPolynomial (BorelIdx (typeD (2 * m) (by omega))) K) :=
  fun i j => if hij : i ≠ j then X (Sum.inr (plusRootD m hm i j hij)) else 0

/-- Generic equality of a sum over `minPartSet (typeD (2*m)) ω_{2m}` with `pfaffian` in any ring. -/
private theorem sum_minPartSetD_eq_pfaffian {R : Type} [CommRing R]
    (m : ℕ) (hm : 2 ≤ m) (g : ↥(typeD (2 * m) (by omega)).posRoots → R) :
    ∑ S ∈ minPartSet (typeD (2 * m) (by omega)) (spinWeightD m hm), ∏ β ∈ S, g β =
      pfaffian (fun i j : Fin (2 * m) => if hij : i ≠ j then g (plusRootD m hm i j hij) else 0) := by
  unfold pfaffian
  rw [← Finset.sum_attach (minPartSet (typeD (2 * m) (by omega)) (spinWeightD m hm))]
  symm
  refine Fintype.sum_equiv (matchingToPartD m hm) _ _ fun f => ?_
  change (∏ e ∈ matchingEdges f, if hij : e.1 ≠ e.2 then g (plusRootD m hm e.1 e.2 hij) else 0) =
    ∏ β ∈ matchingSetD m hm f, g β
  have hinj : Function.Injective (fun e : ↥(matchingEdges f) =>
      plusRootD m hm e.val.1 e.val.2 (ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1)) := by
    intro e₁ e₂ h
    have h1 := ((mem_matchingEdges f e₁.val).mp e₁.property).1
    have h2 := ((mem_matchingEdges f e₂.val).mp e₂.property).1
    obtain ⟨ha, hb⟩ := (plusRootD_eq_iff m hm (ne_of_lt h1) (ne_of_lt h2) h1 h2).mp h
    exact Subtype.ext (Prod.ext ha hb)
  rw [matchingSetD, Finset.prod_image (fun _ _ _ _ h => hinj h), ← Finset.prod_attach (matchingEdges f)]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hne : e.val.1 ≠ e.val.2 := ne_of_lt ((mem_matchingEdges f e.val).mp e.property).1
  exact dite_eq_left hne

/-- **Pfaffian Formula for Simply Connected `D_{2m}` (`ex:spin`, `degrees.tex` L415–419):**
For every `m ≥ 2`, the partition polynomial `p_{ω_{2m}}` equals the Pfaffian of the
`2m × 2m` alternating matrix `(c_{e_i + e_j})_{i ≠ j}` in `Sym(d_{2m}^*)`, `Q_B`, and `B₁⁻`. -/
theorem typeD_partPoly_eq_pfaffian (K : Type) [Field K] (m : ℕ) (hm : 2 ≤ m) :
    partPoly (typeD (2 * m) (by omega)) K (minPartSet (typeD (2 * m) (by omega)) (spinWeightD m hm)) =
      pfaffian (pfaffianMatrixD K m hm) ∧
    partPolyQB (typeD (2 * m) (by omega)) K (minPartSet (typeD (2 * m) (by omega)) (spinWeightD m hm)) =
      pfaffian (pfaffianMatrixDQB K m hm) ∧
    partPolyBorel (typeD (2 * m) (by omega)) K (minPartSet (typeD (2 * m) (by omega)) (spinWeightD m hm)) =
      pfaffian (pfaffianMatrixDBorel K m hm) :=
  ⟨sum_minPartSetD_eq_pfaffian m hm (negVar (typeD (2 * m) (by omega)) K),
   sum_minPartSetD_eq_pfaffian m hm X,
   sum_minPartSetD_eq_pfaffian m hm (fun β => X (Sum.inr β))⟩

/-- **Full `D_{2m}` Pfaffian Cocycle, `U`-Invariance, and Cascade Evaluation:**
For every `m ≥ 2` and every characteristic-2 field `K`, the `2m × 2m` Pfaffian is a
`dQ`-cocycle on full `d_{2m}` and on `B₁⁻`, is `U`-invariant, and evaluates to `1` on `X`. -/
theorem typeD_pfaffian_cocycle (K : Type) [Field K] [CharP K 2] (m : ℕ) (hm : 2 ≤ m) :
    chevDer (typeD (2 * m) (by omega)) K (pfaffian (pfaffianMatrixD K m hm)) = 0 ∧
    borelDer (typeD (2 * m) (by omega)) K (pfaffian (pfaffianMatrixDBorel K m hm)) = 0 ∧
    (∀ (α : ↥(typeD (2 * m) (by omega)).posRoots) (t : K),
      posRootAction (typeD (2 * m) (by omega)) K α t (pfaffian (pfaffianMatrixDQB K m hm)) =
        pfaffian (pfaffianMatrixDQB K m hm)) ∧
    cascadeEval (typeD (2 * m) (by omega)) K (pfaffian (pfaffianMatrixD K m hm)) = 1 := by
  have hsl := typeD_isSimplyLaced (2 * m) (by omega)
  have hmin := typeD_even_spin_isSelfDualMinuscule m hm
  obtain ⟨h1, h2, h3⟩ := typeD_partPoly_eq_pfaffian K m hm
  rw [← h1, ← h2, ← h3]
  exact ⟨simplyLaced_partPoly_cocycle hsl hmin,
    simplyLaced_partPoly_borel_cocycle hsl hmin,
    fun α t => simplyLaced_partPoly_U_invariant hsl hmin α t,
    simplyLaced_partPoly_cascadeEval hsl hmin⟩

/-! ### Explicit `D₄` degree-2, 3-term Pfaffian (`degrees.tex` L429–431) -/

/-- Explicit 3-term Pfaffian `M 0 1 * M 2 3 + M 0 2 * M 1 3 + M 0 3 * M 1 2` for any `4 × 4` matrix. -/
theorem pfaffian_four {R : Type} [CommRing R] (M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R) :
    pfaffian M = M 0 1 * M 2 3 + M 0 2 * M 1 3 + M 0 3 * M 1 2 := by
  let f1 : PerfectMatching 2 :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide, by decide⟩
  let f2 : PerfectMatching 2 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide⟩
  let f3 : PerfectMatching 2 :=
    ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide, by decide⟩
  have h12 : f1 ≠ f2 := fun h => by
    have := congrArg (fun f : PerfectMatching 2 => f.val 0) h; revert this; decide
  have h13 : f1 ≠ f3 := fun h => by
    have := congrArg (fun f : PerfectMatching 2 => f.val 0) h; revert this; decide
  have h23 : f2 ≠ f3 := fun h => by
    have := congrArg (fun f : PerfectMatching 2 => f.val 0) h; revert this; decide
  have huniv : (Finset.univ : Finset (PerfectMatching 2)) = {f1, f2, f3} := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, card_perfectMatching 2,
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    decide
  have he1 : matchingEdges f1 = {(0, 1), (2, 3)} := by
    ext ⟨a, b⟩; rw [mem_matchingEdges]; fin_cases a <;> fin_cases b <;> decide
  have he2 : matchingEdges f2 = {(0, 2), (1, 3)} := by
    ext ⟨a, b⟩; rw [mem_matchingEdges]; fin_cases a <;> fin_cases b <;> decide
  have he3 : matchingEdges f3 = {(0, 3), (1, 2)} := by
    ext ⟨a, b⟩; rw [mem_matchingEdges]; fin_cases a <;> fin_cases b <;> decide
  unfold pfaffian
  rw [huniv, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton, he1, he2, he3,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  ring

/-- **Explicit `D₄` Degree-2, 3-Term Pfaffian (`degrees.tex` L429–431):**
In type `D₄` (`m = 2`), the spin partition set has cardinality `3`, degree `2`, and its
polynomial equals `c_{01} c_{23} + c_{02} c_{13} + c_{03} c_{12}`, giving a nonzero
degree-2 cocycle of weight `2ω₄` already on `B₁⁻` and on full `d₄`. -/
theorem typeD4_spin_explicit (K : Type) [Field K] [CharP K 2] :
    (minPartSet (typeD 4 (by omega)) (spinWeightD 2 le_rfl)).card = 3 ∧
    (cascadeSupport (typeD 4 (by omega)) (spinWeightD 2 le_rfl)).card = 2 ∧
    pfaffian (pfaffianMatrixD K 2 le_rfl) =
      negVar (typeD 4 _) K (plusRootD 2 le_rfl 0 1 (by decide)) *
        negVar (typeD 4 _) K (plusRootD 2 le_rfl 2 3 (by decide)) +
      negVar (typeD 4 _) K (plusRootD 2 le_rfl 0 2 (by decide)) *
        negVar (typeD 4 _) K (plusRootD 2 le_rfl 1 3 (by decide)) +
      negVar (typeD 4 _) K (plusRootD 2 le_rfl 0 3 (by decide)) *
        negVar (typeD 4 _) K (plusRootD 2 le_rfl 1 2 (by decide)) ∧
    chevDer (typeD 4 (by omega)) K (pfaffian (pfaffianMatrixD K 2 le_rfl)) = 0 ∧
    borelDer (typeD 4 (by omega)) K (pfaffian (pfaffianMatrixDBorel K 2 le_rfl)) = 0 ∧
    cascadeEval (typeD 4 (by omega)) K (pfaffian (pfaffianMatrixD K 2 le_rfl)) = 1 := by
  obtain ⟨hc1, hc2, _, hc4⟩ := typeD_pfaffian_cocycle K 2 le_rfl
  refine ⟨by simpa [doubleFactorial] using typeD_spin_partSet_card 2 le_rfl,
    typeD_spin_cascadeSupport_card 2 le_rfl, ?_, hc1, hc2, hc4⟩
  rw [pfaffian_four]
  simp only [pfaffianMatrixD, dite_eq_left (show (0 : Fin 4) ≠ 1 by decide),
    dite_eq_left (show (2 : Fin 4) ≠ 3 by decide),
    dite_eq_left (show (0 : Fin 4) ≠ 2 by decide),
    dite_eq_left (show (1 : Fin 4) ≠ 3 by decide),
    dite_eq_left (show (0 : Fin 4) ≠ 3 by decide),
    dite_eq_left (show (1 : Fin 4) ≠ 2 by decide)]

end
end CharTwo.Spin
