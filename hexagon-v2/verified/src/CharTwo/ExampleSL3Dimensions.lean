import CharTwo.ExampleSL3Cone

/-! # Hilbert series of `Diag` and the restricted nullcone of `SL₃`

We prove the exact dimension formula of Example `ex:sl3` (`degrees.tex` lines 183–207):
- `Module.finrank K (P6Piece K p q) = Nat.choose (p + 2) 2 * Nat.choose (q + 2) 2`,
- `Module.finrank K (RPiece K a a) = Nat.choose (a + 2) 2 ^ 2 - Nat.choose (a + 1) 2 ^ 2 = (a + 1) ^ 3`,
- `Module.finrank K (DiagPiece K a) = (a + 1) ^ 3`,
- `Module.finrank K ((group K).coneDegree a) = (a + 1) ^ 3`.
-/

namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false

open MvPolynomial

/-! ## Combinatorial identity `C(a+2, 2)² - C(a+1, 2)² = (a+1)³` -/

theorem two_mul_choose_two (n : ℕ) : 2 * Nat.choose (n + 1) 2 = n * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    ring

theorem choose_sq_sub_eq_cube (a : ℕ) :
    Nat.choose (a + 2) 2 ^ 2 - Nat.choose (a + 1) 2 ^ 2 = (a + 1) ^ 3 := by
  have h1 := two_mul_choose_two (a + 1)
  have h2 := two_mul_choose_two a
  have hle : Nat.choose (a + 1) 2 ≤ Nat.choose (a + 2) 2 := Nat.choose_le_succ (a + 1) 2
  have hle2 : Nat.choose (a + 1) 2 ^ 2 ≤ Nat.choose (a + 2) 2 ^ 2 :=
    Nat.pow_le_pow_left hle 2
  have h4 : 4 * (Nat.choose (a + 2) 2 ^ 2 - Nat.choose (a + 1) 2 ^ 2) = 4 * (a + 1) ^ 3 := by
    zify [hle2]
    have h1z : (2 * Nat.choose (a + 2) 2 : ℤ) = (a + 1 : ℤ) * (a + 2) := by exact_mod_cast h1
    have h2z : (2 * Nat.choose (a + 1) 2 : ℤ) = (a : ℤ) * (a + 1) := by exact_mod_cast h2
    nlinarith
  omega

/-! ## Counting degree-`n` monomials in 3 variables -/

private abbrev Triples (n : ℕ) := {v : Fin 3 → ℕ // v 0 + v 1 + v 2 = n}

private def triplesToPairs (n : ℕ) :
    Triples n ≃ {p : Fin (n + 1) × Fin (n + 1) // p.1.val + p.2.val ≤ n} where
  toFun v := ⟨(⟨v.val 0, by have := v.prop; omega⟩, ⟨v.val 1, by have := v.prop; omega⟩),
    by have := v.prop; dsimp; omega⟩
  invFun p := ⟨![p.val.1.val, p.val.2.val, n - p.val.1.val - p.val.2.val], by
    have := p.prop; simp; omega⟩
  left_inv v := by
    apply Subtype.ext; ext i
    have hv := v.prop
    fin_cases i <;> simp
    omega
  right_inv p := by
    apply Subtype.ext; ext; simp; simp

private instance triples_fintype (n : ℕ) : Fintype (Triples n) :=
  Fintype.ofEquiv _ (triplesToPairs n).symm

private theorem card_triples (n : ℕ) : Fintype.card (Triples n) = Nat.choose (n + 2) 2 := by
  induction n with
  | zero =>
    have h1 : Fintype.card (Triples 0) = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨0, by simp⟩, fun v => ?_⟩
      apply Subtype.ext; ext i
      have hv := v.prop
      fin_cases i <;> simp <;> omega
    exact h1
  | succ n ih =>
    let e : Triples (n + 1) ≃ Fin (n + 2) ⊕ Triples n :=
      { toFun := fun v =>
          if h0 : v.val 0 = 0 then
            Sum.inl ⟨v.val 1, by have := v.prop; omega⟩
          else
            Sum.inr ⟨![v.val 0 - 1, v.val 1, v.val 2], by have := v.prop; simp; omega⟩
        invFun := fun s =>
          match s with
          | Sum.inl k => ⟨![0, k.val, n + 1 - k.val], by have := k.isLt; simp; omega⟩
          | Sum.inr w => ⟨![w.val 0 + 1, w.val 1, w.val 2], by have := w.prop; simp; omega⟩
        left_inv := fun v => by
          apply Subtype.ext
          by_cases h0 : v.val 0 = 0
          · simp only [dite_eq_left h0]
            ext i; have := v.prop; fin_cases i <;> simp <;> omega
          · simp only [dite_eq_right h0]
            ext i; have := v.prop; fin_cases i <;> simp; omega
        right_inv := fun s => by
          rcases s with k | w
          · simp
          · have hne : (![w.val 0 + 1, w.val 1, w.val 2] : Fin 3 → ℕ) 0 ≠ 0 := by simp
            dsimp only
            rw [dite_eq_right hne]
            congr 1
            apply Subtype.ext; ext i; fin_cases i <;> simp }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, ih]
    conv_rhs =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]

/-! ## Dimension of `P6Piece K p q` -/

variable (K : Type) [Field K]

private def monOf {p q : ℕ} (uv : Triples p × Triples q) : Fin 6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    ![uv.1.val 0, uv.1.val 1, uv.1.val 2, uv.2.val 0, uv.2.val 1, uv.2.val 2]

private theorem monOf_deg {p q : ℕ} (uv : Triples p × Triples q) :
    xDeg (monOf uv) = p ∧ yDeg (monOf uv) = q := by
  exact ⟨uv.1.prop, uv.2.prop⟩

private theorem monOf_injective (p q : ℕ) : Function.Injective (@monOf p q) := by
  intro a b h
  have hfun : ∀ k : Fin 6, monOf a k = monOf b k := fun k => congrArg (fun f => f k) h
  ext1
  · apply Subtype.ext; ext i
    fin_cases i
    · exact hfun 0
    · exact hfun 1
    · exact hfun 2
  · apply Subtype.ext; ext i
    fin_cases i
    · exact hfun 3
    · exact hfun 4
    · exact hfun 5

private theorem monOf_surj {p q : ℕ} (d : Fin 6 →₀ ℕ) (hd : xDeg d = p ∧ yDeg d = q) :
    ∃ uv : Triples p × Triples q, monOf uv = d := by
  refine ⟨(⟨![d 0, d 1, d 2], hd.1⟩, ⟨![d 3, d 4, d 5], hd.2⟩), ?_⟩
  ext k
  fin_cases k <;> rfl

private def basisP6Piece (p q : ℕ) :
    Module.Basis (Triples p × Triples q) K (P6Piece K p q) :=
  Module.Basis.mk (v := fun uv => ⟨monomial (monOf uv) 1,
    (mem_P6Piece_iff K p q _).mpr (by rw [projBideg_monomial, ite_eq_left (monOf_deg uv)])⟩)
    (by
      have hli : LinearIndependent K (fun uv : Triples p × Triples q =>
          (monomial (monOf uv) (1 : K) : P6 K)) :=
        (basisMonomials (Fin 6) K).linearIndependent.comp monOf (monOf_injective p q)
      exact LinearIndependent.of_comp (P6Piece K p q).subtype hli)
    (by
      intro ⟨f, hf⟩ _
      have hsupp := (mem_P6Piece_coeff K p q f).mp hf
      rw [show (⟨f, hf⟩ : P6Piece K p q) =
          ∑ d ∈ f.support.attach, f.coeff d.val •
            (⟨monomial d.val 1, (mem_P6Piece_iff K p q _).mpr
              (by rw [projBideg_monomial, ite_eq_left (hsupp d.val d.prop)])⟩ : P6Piece K p q) from by
        apply Subtype.ext
        change f = (P6Piece K p q).subtype (∑ d ∈ f.support.attach,
          f.coeff d.val • (⟨monomial d.val 1, _⟩ : P6Piece K p q))
        rw [map_sum]
        conv_lhs => rw [f.as_sum]
        rw [← Finset.sum_attach f.support]
        refine Finset.sum_congr rfl fun d _ => ?_
        change monomial d.val (f.coeff d.val) = f.coeff d.val • monomial d.val 1
        rw [smul_monomial, smul_eq_mul, mul_one]]
      refine Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ ?_
      obtain ⟨uv, huv⟩ := monOf_surj d.val (hsupp d.val d.prop)
      refine Submodule.subset_span ⟨uv, ?_⟩
      exact Subtype.ext (by simp [huv]))

/-! ## Exact sequence `0 → P6_{a,a} →[· q] P6_{a+1,a+1} → R_{a+1,a+1} → 0` -/

theorem finrank_P6Piece (p q : ℕ) :
    Module.finrank K (P6Piece K p q) = Nat.choose (p + 2) 2 * Nat.choose (q + 2) 2 := by
  rw [Module.finrank_eq_card_basis (basisP6Piece K p q), Fintype.card_prod,
    card_triples, card_triples]

private def mulQMap (a : ℕ) : P6Piece K a a →ₗ[K] P6Piece K (a + 1) (a + 1) where
  toFun f := ⟨qPoly K * f.val, (mem_P6Piece_iff K (a + 1) (a + 1) _).mpr (by
    rw [projBideg_qPoly_mul]
    have hne : ¬ (a + 1 = 0 ∨ a + 1 = 0) := by omega
    rw [ite_eq_right hne, Nat.add_sub_cancel, (mem_P6Piece_iff K a a f.val).mp f.prop])⟩
  map_add' f g := Subtype.ext (mul_add _ _ _)
  map_smul' c f := Subtype.ext (mul_smul_comm c _ _)

private theorem mulQMap_injective (a : ℕ) : Function.Injective (mulQMap K a) := by
  intro f g h
  apply Subtype.ext
  have hval : qPoly K * f.val = qPoly K * g.val := congrArg Subtype.val h
  exact mul_left_cancel₀ (qPoly_prime K).ne_zero hval

private def projRMap (a : ℕ) : P6Piece K a a →ₗ[K] RPiece K a a where
  toFun f := ⟨mkR K f.val, ⟨mkR K f.val, by
    rw [rProjBideg_mk, (mem_P6Piece_iff K a a f.val).mp f.prop]⟩⟩
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_smul' c f := Subtype.ext (map_smul _ _ _)

private theorem projRMap_surjective (a : ℕ) : Function.Surjective (projRMap K a) := by
  rintro ⟨x, r, rfl⟩
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (qIdeal K) r
  refine ⟨⟨projBideg K a a g, ⟨g, rfl⟩⟩, Subtype.ext ?_⟩
  exact (rProjBideg_mk K a a g).symm

private theorem ker_projRMap_zero : LinearMap.ker (projRMap K 0) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  apply Subtype.ext
  have h0 : mkR K f.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hf)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hproj := (mem_P6Piece_iff K 0 0 f.val).mp f.prop
  rw [← hproj, hg, projBideg_qPoly_mul, ite_eq_left (Or.inl rfl)]
  rfl

private theorem ker_projRMap_succ (a : ℕ) :
    LinearMap.ker (projRMap K (a + 1)) = LinearMap.range (mulQMap K a) := by
  apply le_antisymm
  · intro f hf
    have h0 : mkR K f.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hf)
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    refine ⟨⟨projBideg K a a g, ⟨g, rfl⟩⟩, Subtype.ext ?_⟩
    have hproj := (mem_P6Piece_iff K (a + 1) (a + 1) f.val).mp f.prop
    rw [← hproj, hg, projBideg_qPoly_mul]
    have hne : ¬ (a + 1 = 0 ∨ a + 1 = 0) := by omega
    rw [ite_eq_right hne, Nat.add_sub_cancel]
    rfl
  · rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change mkR K (qPoly K * f.val) = 0
    rw [map_mul, show mkR K (qPoly K) = 0 from r_relation K, zero_mul]

theorem finrank_RPiece_choose (a : ℕ) :
    Module.finrank K (RPiece K a a) =
      Nat.choose (a + 2) 2 ^ 2 - Nat.choose (a + 1) 2 ^ 2 := by
  cases a with
  | zero =>
    have heq : P6Piece K 0 0 ≃ₗ[K] RPiece K 0 0 :=
      LinearEquiv.ofBijective (projRMap K 0)
        ⟨LinearMap.ker_eq_bot.mp (ker_projRMap_zero K), projRMap_surjective K 0⟩
    rw [← heq.finrank_eq, finrank_P6Piece]
    decide
  | succ a =>
    have : Module.Finite K (P6Piece K (a + 1) (a + 1)) :=
      Module.Finite.of_basis (basisP6Piece K (a + 1) (a + 1))
    have : Module.Finite K (P6Piece K a a) :=
      Module.Finite.of_basis (basisP6Piece K a a)
    have hrk := LinearMap.finrank_range_add_finrank_ker (projRMap K (a + 1))
    have hr_top : LinearMap.range (projRMap K (a + 1)) = ⊤ :=
      LinearMap.range_eq_top.mpr (projRMap_surjective K (a + 1))
    have hker : Module.finrank K (LinearMap.ker (projRMap K (a + 1))) =
        Module.finrank K (P6Piece K a a) := by
      rw [ker_projRMap_succ]
      exact (LinearEquiv.ofInjective (mulQMap K a) (mulQMap_injective K a)).finrank_eq.symm
    rw [hr_top, finrank_top, hker, finrank_P6Piece, finrank_P6Piece] at hrk
    rw [pow_two, pow_two, show a + 1 + 1 = a + 2 by omega]
    omega

theorem finrank_RPiece (a : ℕ) :
    Module.finrank K (RPiece K a a) = (a + 1) ^ 3 := by
  rw [finrank_RPiece_choose, choose_sq_sub_eq_cube]

/-! ## Transfer to `DiagPiece` and `(group K).coneDegree` -/

def diagPieceEquivRPiece (a : ℕ) : DiagPiece K a ≃ₗ[K] RPiece K a a where
  toFun x := ⟨x.val.val, x.prop⟩
  invFun y := ⟨⟨y.val, RPiece_le_Diag K a y.prop⟩, y.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_DiagPiece (a : ℕ) :
    Module.finrank K (DiagPiece K a) = (a + 1) ^ 3 := by
  rw [(diagPieceEquivRPiece K a).finrank_eq, finrank_RPiece]

theorem finrank_coneDegree [CharP K 2] (a : ℕ) :
    Module.finrank K ((group K).coneDegree a) = (a + 1) ^ 3 := by
  let e : (group K).coneDegree a ≃ₗ[K] DiagPiece K a :=
    { toFun := fun x => ⟨coneIso K x.val, (coneIso_graded K a x.val).mpr x.prop⟩
      invFun := fun y => ⟨(coneIso K).symm y.val,
        (coneIso_graded K a _).mp (by rw [(coneIso K).apply_symm_apply]; exact y.prop)⟩
      left_inv := fun x => Subtype.ext ((coneIso K).symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext ((coneIso K).apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (map_add (coneIso K) x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul (coneIso K) c x.val) }
  rw [e.finrank_eq, finrank_DiagPiece]

end
end CharTwo.SL3
