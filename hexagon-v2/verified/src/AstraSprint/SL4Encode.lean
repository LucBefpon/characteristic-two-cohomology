import AstraSprint.SL4Rank

/-!
The radix-six substitution is injective on every homogeneous component through
degree five. The recursive enumeration spans each entire component, regardless
of the order used for the alphabet.
-/

namespace CharTwo.AstraSprint.SL4
noncomputable section
open MvPolynomial
set_option autoImplicit false

abbrev Q (K : Type) [Field K] := MvPolynomial Letter K
abbrev layer (K : Type) [Field K] (q : ℕ) := homogeneousSubmodule Letter K q

variable (K : Type) [Field K]

def word : List Letter → Q K
  | [] => 1
  | i :: is => X i * word is

theorem combinations_length (q : ℕ) (al : List Letter) (w : List Letter)
    (hw : w ∈ combinations q al) : w.length = q := by
  induction q generalizing al w with
  | zero => simp only [combinations, List.mem_singleton] at hw; simp [hw]
  | succ q ih =>
    induction al with
    | nil => simp [combinations, prepend] at hw
    | cons i is hi =>
      rw [combinations, prepend, List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        rw [List.length_cons, ih _ _ hv]
      · exact hi hw

theorem word_degree (w : List Letter) : (word K w).IsHomogeneous w.length := by
  induction w with
  | nil =>
    rw [word, List.length_nil]
    exact isHomogeneous_one _ _
  | cons i w ih =>
    rw [word, List.length_cons, mul_comm]
    exact ih.mul (isHomogeneous_X K i)

theorem combinations_complete (q : ℕ) (al : List Letter) (d : Letter →₀ ℕ)
    (hd : Finsupp.degree d = q) (hs : ∀ i, d i ≠ 0 → i ∈ al) :
    ∃ w ∈ combinations q al, word K w = monomial d 1 := by
  induction q generalizing al d with
  | zero =>
    have := (Finsupp.degree_eq_zero_iff d).mp hd
    subst d
    exact ⟨[], by simp [combinations], by simp [word, monomial_zero']⟩
  | succ q ih =>
    induction al with
    | nil =>
      have hd0 : d = 0 := by
        ext i
        by_contra hn
        exact List.not_mem_nil (hs i hn)
      simp [hd0] at hd
    | cons i is hi =>
      rw [combinations, prepend]
      by_cases h : d i = 0
      · obtain ⟨w, hw, he⟩ := hi fun j hj =>
          (List.mem_cons.mp (hs j hj)).resolve_left (by rintro rfl; contradiction)
        exact ⟨w, List.mem_append_right _ hw, he⟩
      · let e := d - Finsupp.single i 1
        have he : e + Finsupp.single i 1 = d :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
        have hq : Finsupp.degree e = q := by
          rw [← he, map_add, Finsupp.degree_single] at hd
          omega
        have hes : ∀ j, e j ≠ 0 → j ∈ i :: is := by
          intro j hj
          apply hs j
          rw [← he, Finsupp.add_apply]
          omega
        obtain ⟨v, hv, hvd⟩ := ih _ _ hq hes
        refine ⟨i :: v, List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩), ?_⟩
        rw [word, hvd, ← he, monomial_add_single, pow_one, mul_comm]

theorem alphabet_full : ∀ i : Letter, i ∈ alphabet := by decide

/-- Test inclusion of a homogeneous component using the enumerated words. -/
theorem layer_le (q : ℕ) (S : Submodule K (Q K)) :
    layer K q ≤ S ↔ ∀ w ∈ combinations q alphabet, word K w ∈ S := by
  constructor
  · intro h w hw
    apply h
    rw [layer, mem_homogeneousSubmodule, ← combinations_length _ _ _ hw]
    exact word_degree K w
  · intro h p hp
    have hdeg := Vertex.hom_nat.mpr ((mem_homogeneousSubmodule _ _).mp hp)
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro d hd
    have hq : Finsupp.degree d = q := Int.natCast_inj.mp (hdeg (mem_support_iff.mp hd))
    obtain ⟨w, hw, he⟩ := combinations_complete K q alphabet d hq fun i _ => alphabet_full i
    have hm := S.smul_mem (p.coeff d) (h w hw)
    rwa [he, smul_monomial, smul_eq_mul, mul_one] at hm

def exponent (d : Letter →₀ ℕ) : ℕ := ∑ i, place i * d i

theorem digits_sum {n : ℕ} (f : Fin n → ℕ) :
    Nat.ofDigits 6 (List.ofFn f) = ∑ i, 6 ^ i.val * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem exponent_inj (d e : Letter →₀ ℕ) (hd : Finsupp.degree d < 6) (he : Finsupp.degree e < 6)
    (h : exponent d = exponent e) : d = e := by
  have h' : Nat.ofDigits 6 (List.ofFn d) = Nat.ofDigits 6 (List.ofFn e) := by
    rw [digits_sum, digits_sum]
    exact h
  have bound (a : Letter →₀ ℕ) (ha : Finsupp.degree a < 6) :
      ∀ l ∈ List.ofFn a, l < 6 := by
    intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact lt_of_le_of_lt (Finsupp.le_degree i a) ha
  have eq := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 6) (by simp)
    (bound d hd) (bound e he) h'
  exact DFunLike.coe_injective (List.ofFn_injective eq)

def encode : Q K →ₐ[K] Polynomial K := aeval fun i => Polynomial.X ^ place i

theorem encode_word (w : List Letter) : encode K (word K w) = Polynomial.X ^ monCode w := by
  induction w with
  | nil => simp [word, monCode]
  | cons i is ih =>
    rw [word, map_mul, ih, monCode, pow_add]
    simp [encode]

theorem encode_monomial (d : Letter →₀ ℕ) (a : K) :
    encode K (monomial d a) = Polynomial.C a * Polynomial.X ^ exponent d := by
  rw [encode, aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (by intro i; exact pow_zero _)]
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, exponent]

theorem encode_injective_layer {q : ℕ} (hq : q < 6) (S : Submodule K (Q K))
    (hs : S ≤ layer K q) :
    Function.Injective ((encode K).toLinearMap.domRestrict S) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  rintro ⟨p, hp⟩ hx
  change encode K p = 0 at hx
  have hdeg : ∀ d ∈ p.support, Finsupp.degree d < 6 := by
    intro d hd
    have h := Vertex.hom_nat.mpr ((mem_homogeneousSubmodule _ _).mp (hs hp))
    exact lt_of_eq_of_lt (Int.natCast_inj.mp (h (mem_support_iff.mp hd))) hq
  apply Subtype.ext
  change p = 0
  apply MvPolynomial.ext
  intro d
  rw [AddMonoidAlgebra.coeff_zero]
  by_contra hd
  have hm := MvPolynomial.mem_support_iff.mpr hd
  have hsum := congrArg (Polynomial.lcoeff K (exponent d)) hx
  rw [map_zero, p.as_sum, map_sum, map_sum, Finset.sum_eq_single_of_mem d hm] at hsum
  · change (encode K (monomial d (p.coeff d))).coeff (exponent d) = 0 at hsum
    rw [encode_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl,
      mul_one] at hsum
    contradiction
  · intro e he hne
    change (encode K (monomial e (p.coeff e))).coeff (exponent d) = 0
    rw [encode_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right (fun h => hne (exponent_inj _ _ (hdeg _ he) (hdeg _ hm) h.symm)), mul_zero]

variable [CharP K 2]

theorem mapped_rank (q j : ℕ) (hj : j < 6) (A : Q K →ₗ[K] Q K)
    (ha : (layer K q).map A ≤ layer K j)
    (r : List Letter → Row) (hr : ∀ w, value K (r w) = encode K (A (word K w)))
    (hn : countRank ((combinations q alphabet).map r) ≠ 0) :
    Module.finrank K ((layer K q).map A) = countRank ((combinations q alphabet).map r) := by
  rw [← LinearMap.finrank_range_of_inj (encode_injective_layer K hj _ ha),
    LinearMap.range_domRestrict, ← rank_spec K _ hn]
  have h (S : Submodule K (Polynomial K)) :
      ((layer K q).map A).map (encode K).toLinearMap ≤ S ↔
      space K ((combinations q alphabet).map r) ≤ S := by
    rw [Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap, layer_le, space_le]
    simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply, List.forall_mem_map, hr]
  exact congrArg (fun E : Submodule K (Polynomial K) => Module.finrank K E)
    (le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl))

theorem layer_rank {q : ℕ} (hq : q < 6) (hn : sourceRank q ≠ 0) :
    Module.finrank K (layer K q) = sourceRank q := by
  have h := mapped_rank K q q hq LinearMap.id (by rw [Submodule.map_id])
    (fun w => [monCode w]) (by intro w; simp [encode_word]) hn
  rw [Submodule.map_id] at h
  exact h

end
end CharTwo.AstraSprint.SL4
