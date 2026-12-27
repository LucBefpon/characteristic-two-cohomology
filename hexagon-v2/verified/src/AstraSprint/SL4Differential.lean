import AstraSprint.SL4Encode

/-!
Identify the sparse columns with the polynomial differential of the pinned
Chevalley restricted Lie algebra, using the original structure constants.
-/
namespace CharTwo.AstraSprint.SL4
noncomputable section
open MvPolynomial G2SL4
set_option autoImplicit false

variable (K : Type) [Field K]

theorem value_shift (x : ℕ) (xs : Row) :
    value K (xs.map (x + ·)) = Polynomial.X ^ x * value K xs := by
  induction xs with
  | nil => simp
  | cons y ys ih => rw [List.map_cons, value_cons, value_cons, ih, pow_add, mul_add]

theorem value_flat (l : List Letter) (f : Letter → Row) :
    value K (l.flatMap f) = (l.map fun x => value K (f x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons, value_append, ih, List.map_cons, List.sum_cons]

theorem value_range (f : Letter → Row) :
    value K ((List.finRange 14).flatMap f) = ∑ i : Letter, value K (f i) := by
  rw [value_flat, List.finRange, List.map_ofFn, List.sum_ofFn]
  rfl

theorem value_table (k : Letter) :
    value K (table k) = value K (raw k) :=
  ((List.perm_insertionSort (· ≤ ·) (raw k)).map (fun i => (Polynomial.X : Polynomial K) ^ i)).sum_eq

variable [CharP K 2]

theorem rsq_coord (i k : Letter) :
    (g2Basis K).coord k ((g2RLie K).rsq (g2Basis K i)) =
      if k.val < 2 ∧ i = k then 1 else 0 := by
  rw [Module.Basis.coord_apply]
  change (g2Rsq K (g2Basis K i)) k = _
  rw [g2Rsq]
  have h : (∑ a : Letter, ∑ b : Letter, if a < b then
      (g2Basis K i) a * (g2Basis K i) b * boolToK K (g2StructB a b k) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : a < b
    · rw [ite_eq_left hab]
      by_cases hai : a = i
      · subst a
        simp [g2Basis, Pi.basisFun_apply, hab.ne']
      · simp [g2Basis, Pi.basisFun_apply, Pi.single_apply, hai]
    · rw [ite_eq_right hab]
  rw [h, add_zero]
  by_cases hk : k.val < 2
  · by_cases hik : i = k
    · subst i; simp [hk, g2Basis]
    · simp [hk, g2Basis, Pi.basisFun_apply, hik, Ne.symm hik]
  · simp [hk]

theorem bracket_coord (i j k : Letter) :
    (g2Basis K).coord k ((g2RLie K).bracket (g2Basis K i) (g2Basis K j)) =
      boolToK K (g2StructB i j k) := by
  rw [Module.Basis.coord_apply]
  change (∑ a : Letter, ∑ b : Letter,
    (g2Basis K i) a * (g2Basis K j) b * boolToK K (g2StructB a b k)) = _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [g2Basis]
    · intro b _ hb
      simp [g2Basis, Pi.basisFun_apply, hb]
    · simp
  · intro a _ ha
    simp [g2Basis, Pi.basisFun_apply, Pi.single_apply, ha]
  · simp

theorem table_spec (k : Letter) :
    value K (table k) = encode K ((g2D K).d (X k)) := by
  change value K (table k) = encode K ((g2RLie K).polyDer (g2Basis K) (X k))
  rw [value_table, raw, value_append, value_range,
    RestrictedLie.polyDer_X, RestrictedLie.polyQuad, map_add, map_sum, map_sum]
  congr 1
  · rw [Finset.sum_eq_single k]
    · rw [rsq_coord]
      by_cases hk : k.val < 2
      · simp [hk, encode, pow_add, pow_two]
      · simp [hk]
    · intro i _ hi
      rw [rsq_coord]; simp [hi]
    · simp
  · simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [value_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bracket_coord]
    by_cases hij : i < j
    · by_cases hb : g2StructB i j k
      · simp [hij, hb, boolToK, encode, pow_add]
      · simp [hij, hb, boolToK]
    · simp [hij]

theorem derivCode_spec (w : List Letter) :
    value K (derivCode w) = encode K ((g2D K).d (word K w)) := by
  induction w with
  | nil => simp [word, derivCode, Derivation.map_one_eq_zero]
  | cons i w ih =>
    rw [word, Differential.product, map_add, map_mul, map_mul,
      encode_word, derivCode, value_plus, value_shift, value_shift, ih, table_spec]
    simp [encode]

abbrev image (q : ℕ) : Submodule K (Q K) := (layer K q).map (g2D K).d.toLinearMap

theorem quadratic : Vertex.Quadratic (g2D K) :=
  (g2RLie K).polyD_quadratic (g2Basis K)

theorem image_le (q : ℕ) : image K q ≤ layer K (q + 1) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (quadratic K).graded hx

theorem image_rank {q : ℕ} (hq : q < 5) (hn : derivRank q ≠ 0) :
    Module.finrank K (image K q) = derivRank q :=
  mapped_rank K q (q+1) (by omega) (g2D K).d.toLinearMap (image_le K q)
    derivCode (derivCode_spec K) hn

set_option maxHeartbeats 1500000 in
theorem check_one : derivRank 1 = 14 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem check_three : derivRank 3 = 490 := by decide +kernel

theorem rank_d1 : Module.finrank K (image K 1) = 14 :=
  (image_rank K (by decide : 1 < 5) (by rw [check_one]; decide)).trans check_one

theorem rank_d3 : Module.finrank K (image K 3) = 490 :=
  (image_rank K (by decide : 3 < 5) (by rw [check_three]; decide)).trans check_three

theorem rank_d2 : Module.finrank K (image K 2) = 70 :=
  (image_rank K (by decide : 2 < 5) (by rw [check_two]; decide)).trans check_two

theorem rank_d4 : Module.finrank K (image K 4) = 1722 :=
  (image_rank K (by decide : 4 < 5) (by rw [check_four]; decide)).trans check_four

end
end CharTwo.AstraSprint.SL4
