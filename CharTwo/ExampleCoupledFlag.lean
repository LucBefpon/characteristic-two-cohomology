import CharTwo.ExampleCoupledFlagSL2
import CharTwo.ExampleCoupledCohomology
import CharTwo.SymbolPGLTransport

/-!
# Explicit rank-2 flags and root data for `G = (SL₂ × SL₂) / μ₂^diag` and `PGL₂ × PGL₂`

Using the Zariski homeomorphisms `SL₂ × SL₂ → G → PGL₂ × PGL₂` on points over
an algebraically closed field of characteristic two, we build matched rank-2
flags and explicit root data `dataG` (roots `![1, 0]`, `![-1, 2]`; coroots
`![2, 1]`, `![0, 1]`) and `dataAdj` (roots `![1, 0]`, `![0, 1]`; coroots
`![2, 0]`, `![0, 2]`).
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup CharTwo.Lattice

variable (K : Type) [Field K] [CharP K 2]

private theorem pgl2_square_even (a : SL2.Coord K) : a ^ 2 ∈ PGL2.even K := by
  let := SL2.coord_char K
  rw [PGL2.mem_even, pow_two, PGL2.odd_mul, CharTwo.add_self_eq_zero]

private theorem square_adj (z : A2 K) : ∃ b : BAdj K, (adjProj K).pull b = z ^ 2 := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv =>
    obtain ⟨b₁, hb₁⟩ := hu
    obtain ⟨b₂, hb₂⟩ := hv
    refine ⟨b₁ + b₂, ?_⟩
    rw [map_add, hb₁, hb₂]
    exact (@CharTwo.add_sq (A2 K) _ (S2_char K) u v).symm
  | tmul a b =>
    refine ⟨⟨a ^ 2, pgl2_square_even K a⟩ ⊗ₜ[K] ⟨b ^ 2, pgl2_square_even K b⟩, ?_⟩
    change Algebra.TensorProduct.map (PGL2.incl K) (PGL2.incl K)
      (⟨a ^ 2, pgl2_square_even K a⟩ ⊗ₜ[K] ⟨b ^ 2, pgl2_square_even K b⟩) = (a ⊗ₜ[K] b) ^ 2
    rw [Algebra.TensorProduct.map_tmul]
    change (a ^ 2) ⊗ₜ[K] (b ^ 2) = (a ⊗ₜ[K] b) ^ 2
    rw [pow_two, pow_two, pow_two, Algebra.TensorProduct.tmul_mul_tmul _ _ _ _]

variable [IsAlgClosed K]

/-- Zariski homeomorphism `SL₂ × SL₂ → G` on `K`-points. -/
def pointsIso : PGL2.PointIso (S2 K) (group K) where
  e := MulEquiv.ofBijective _ (point_bijective K K)
  pull := by
    intro Z h g hg
    obtain ⟨u, ⟨n, a, c, e⟩, hn, he⟩ := h _ hg
    let f := (projection K).point (R := K)
    exact ⟨fun x => u (f x), ⟨n, fun i => incl K (a i), c, fun x => e (f x)⟩,
      hn, fun _ hy => he _ hy⟩
  push := by
    let f := MulEquiv.ofBijective _ (point_bijective K K)
    intro Z h g hg
    obtain ⟨u, hu, hn, he⟩ := h (f.symm g) hg
    obtain ⟨z, hz⟩ := hu.represent
    let a : Coord K := ⟨z ^ 2, square_even K z⟩
    have e (x : (group K).Point K) : x.eval a = (u (f.symm x)) ^ 2 := by
      rw [hz, ← map_pow]
      exact congrArg (fun y : (group K).Point K => y.eval a) (f.apply_symm_apply x).symm
    refine ⟨fun x => x.eval a, ⟨1, fun _ => a, fun _ => 1, fun _ => by simp⟩, ?_, fun x hx => ?_⟩
    · change g.eval a ≠ 0
      rw [e]; exact pow_ne_zero _ hn
    · change x.eval a = 0
      rw [e, he _ hx, zero_pow (by decide : 2 ≠ 0)]

/-- Zariski homeomorphism `SL₂ × SL₂ → PGL₂ × PGL₂` on `K`-points. -/
def pointsIsoAdj : PGL2.PointIso (S2 K) (Adj K) where
  e := MulEquiv.ofBijective _ (adjProj_point_bijective K K)
  pull := by
    intro Z h g hg
    obtain ⟨u, ⟨n, a, c, e⟩, hn, he⟩ := h _ hg
    let f := (adjProj K).point (R := K)
    exact ⟨fun x => u (f x), ⟨n, fun i => (adjProj K).pull (a i), c, fun x => e (f x)⟩,
      hn, fun _ hy => he _ hy⟩
  push := by
    let f := MulEquiv.ofBijective _ (adjProj_point_bijective K K)
    intro Z h g hg
    obtain ⟨u, hu, hn, he⟩ := h (f.symm g) hg
    obtain ⟨z, hz⟩ := hu.represent
    obtain ⟨a, ha⟩ := square_adj K z
    have e (x : (Adj K).Point K) : x.eval a = (u (f.symm x)) ^ 2 := by
      have h1 : (f.symm x).eval ((adjProj K).pull a) = (f (f.symm x)).eval a := rfl
      rw [f.apply_symm_apply] at h1
      rw [← h1, ha, map_pow, hz]
    refine ⟨fun x => x.eval a, ⟨1, fun _ => a, fun _ => 1, fun _ => by simp⟩, ?_, fun x hx => ?_⟩
    · change g.eval a ≠ 0
      rw [e]; exact pow_ne_zero _ hn
    · change x.eval a = 0
      rw [e, he _ hx, zero_pow (by decide : 2 ≠ 0)]

private def sqrtUnit (s : Kˣ) : Kˣ :=
  Units.mk0 (IsAlgClosed.exists_pow_nat_eq (s : K) (by decide : 0 < 2)).choose (fun h =>
    s.ne_zero (by
      have hr := (IsAlgClosed.exists_pow_nat_eq (s : K) (by decide : 0 < 2)).choose_spec
      rw [h, zero_pow (by decide : 2 ≠ 0)] at hr
      exact hr.symm))

omit [CharP K 2] in
private theorem sqrtUnit_sq (s : Kˣ) : (sqrtUnit K s) ^ 2 = s := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact (IsAlgClosed.exists_pow_nat_eq (s : K) (by decide : 0 < 2)).choose_spec

omit [IsAlgClosed K] in
private theorem unit_sq_inj {x y : Kˣ} (h : x ^ 2 = y ^ 2) : x = y := by
  apply Units.ext
  have h1 : ((x : K) ^ 2) = (y : K) ^ 2 := by
    simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with e | e
  · exact e
  · rwa [CharTwo.neg_eq] at e

private theorem sqrtUnit_sq_self (t : Kˣ) : sqrtUnit K (t ^ 2) = t :=
  unit_sq_inj K (sqrtUnit_sq K (t ^ 2))

private theorem sqrtUnit_one : sqrtUnit K 1 = 1 :=
  unit_sq_inj K ((sqrtUnit_sq K 1).trans (one_pow 2).symm)

private theorem sqrtUnit_mul (s t : Kˣ) :
    sqrtUnit K (s * t) = sqrtUnit K s * sqrtUnit K t :=
  unit_sq_inj K (by rw [mul_pow, sqrtUnit_sq, sqrtUnit_sq, sqrtUnit_sq])

omit [CharP K 2] [IsAlgClosed K] in
private theorem character_two' (a : Lattice 2) (t : TorusPoints K 2) :
    (character a t : K) = ((t 0) ^ (a 0) : Kˣ) * ((t 1) ^ (a 1) : Kˣ) := by
  rw [character, Fin.prod_univ_two, Units.val_mul]

omit [CharP K 2] [IsAlgClosed K] in
private theorem T_S2_eval_gen (t : TorusPoints K 2) (g : GenIdx) :
    ((T_S2 K).τ t).eval (gen K g) =
      match g with
      | (0, (0, 0)) => ((t 0)⁻¹ : Kˣ)
      | (0, (1, 1)) => (t 0 : Kˣ)
      | (1, (0, 0)) => ((t 1)⁻¹ : Kˣ)
      | (1, (1, 1)) => (t 1 : Kˣ)
      | _ => 0 :=
  torusHomS2_eval_gen K t g

section FlagG

private def liftTorusG (s : TorusPoints K 2) : TorusPoints K 2 :=
  ![sqrtUnit K (s 0), s 1 * (sqrtUnit K (s 0))⁻¹]

private theorem liftTorusG_one : liftTorusG K 1 = 1 := by
  funext i; fin_cases i <;> simp [liftTorusG, sqrtUnit_one]

private theorem liftTorusG_mul (s r : TorusPoints K 2) :
    liftTorusG K (s * r) = liftTorusG K s * liftTorusG K r := by
  funext i; fin_cases i
  · exact sqrtUnit_mul K (s 0) (r 0)
  · change s 1 * r 1 * (sqrtUnit K (s 0 * r 0))⁻¹ =
      (s 1 * (sqrtUnit K (s 0))⁻¹) * (r 1 * (sqrtUnit K (r 0))⁻¹)
    rw [sqrtUnit_mul, mul_inv, mul_mul_mul_comm]

private theorem liftTorusG_of_S2 (t : TorusPoints K 2) :
    liftTorusG K ![t 0 ^ 2, t 0 * t 1] = t := by
  funext i; fin_cases i
  · exact sqrtUnit_sq_self K (t 0)
  · simp [liftTorusG, sqrtUnit_sq_self, mul_comm]

private def torusHomG : TorusPoints K 2 →* (group K).Point K where
  toFun s := (projection K).point ((T_S2 K).τ (liftTorusG K s))
  map_one' := by rw [liftTorusG_one, map_one, map_one]
  map_mul' s r := by rw [liftTorusG_mul, map_mul, map_mul]

theorem torusHomG_of_S2 (t : TorusPoints K 2) :
    torusHomG K ![t 0 ^ 2, t 0 * t 1] = (projection K).point ((T_S2 K).τ t) := by
  change (projection K).point ((T_S2 K).τ (liftTorusG K ![t 0 ^ 2, t 0 * t 1])) = _
  rw [liftTorusG_of_S2]

private theorem torusHomG_range :
    (torusHomG K).range = (pointsIso K).sub (T_S2 K).τ.range := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨(T_S2 K).τ (liftTorusG K s), ⟨liftTorusG K s, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨![t 0 ^ 2, t 0 * t 1], torusHomG_of_S2 K t⟩

private theorem torusHomG_eval_q_char (g₁ g₂ : GenIdx) :
    (∀ s, (torusHomG K s).eval (q K g₁ g₂) = 0) ∨
    ∃ d : Lattice 2, ∀ s, (torusHomG K s).eval (q K g₁ g₂) = (character d s : K) := by
  let halfExp : Fin 2 × Fin 2 → ℤ × ℤ
    | (0, 0) => (-1, 0)
    | (0, 1) => (1, 0)
    | (1, 0) => (1, -1)
    | (1, 1) => (-1, 1)
  have hdiag (k i : Fin 2) (s : TorusPoints K 2) :
      ((T_S2 K).τ (liftTorusG K s)).eval (gen K (k, (i, i))) =
        (((sqrtUnit K (s 0)) ^ (halfExp (k, i)).1 * (s 1) ^ (halfExp (k, i)).2 : Kˣ) : K) := by
    fin_cases k <;> fin_cases i
    · exact (T_S2_eval_gen K (liftTorusG K s) (0, (0, 0))).trans (by simp [halfExp, liftTorusG])
    · exact (T_S2_eval_gen K (liftTorusG K s) (0, (1, 1))).trans (by simp [halfExp, liftTorusG])
    · exact (T_S2_eval_gen K (liftTorusG K s) (1, (0, 0))).trans
        (by simp [halfExp, liftTorusG, mul_comm])
    · exact (T_S2_eval_gen K (liftTorusG K s) (1, (1, 1))).trans
        (by simp [halfExp, liftTorusG, mul_comm])
  have hoff (k i j : Fin 2) (hij : i ≠ j) (s : TorusPoints K 2) :
      ((T_S2 K).τ (liftTorusG K s)).eval (gen K (k, (i, j))) = 0 := by
    have h := T_S2_eval_gen K (liftTorusG K s) (k, (i, j))
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> exact h
  have hodd (k i : Fin 2) : (halfExp (k, i)).1 = 1 ∨ (halfExp (k, i)).1 = -1 := by
    fin_cases k <;> fin_cases i <;> decide
  have hval (s : TorusPoints K 2) :
      (torusHomG K s).eval (q K g₁ g₂) =
        ((T_S2 K).τ (liftTorusG K s)).eval (gen K g₁) *
        ((T_S2 K).τ (liftTorusG K s)).eval (gen K g₂) := point_q K _ g₁ g₂
  rcases g₁ with ⟨k₁, ⟨i₁, j₁⟩⟩
  rcases g₂ with ⟨k₂, ⟨i₂, j₂⟩⟩
  by_cases h1 : i₁ ≠ j₁
  · left; intro s; rw [hval, hoff k₁ i₁ j₁ h1 s, zero_mul]
  by_cases h2 : i₂ ≠ j₂
  · left; intro s; rw [hval, hoff k₂ i₂ j₂ h2 s, mul_zero]
  push Not at h1 h2; subst h1; subst h2
  right
  let e₁ := (halfExp (k₁, i₁)).1
  let f₁ := (halfExp (k₁, i₁)).2
  let e₂ := (halfExp (k₂, i₂)).1
  let f₂ := (halfExp (k₂, i₂)).2
  let d₀ := (e₁ + e₂) / 2
  have hd₀ : e₁ + e₂ = 2 * d₀ := by
    rcases hodd k₁ i₁ with h | h <;> rcases hodd k₂ i₂ with h' | h' <;> omega
  refine ⟨![d₀, f₁ + f₂], fun s => ?_⟩
  rw [hval, hdiag, hdiag, character_two', ← Units.val_mul, ← Units.val_mul]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    sqrtUnit K (s 0) ^ e₁ * s 1 ^ f₁ * (sqrtUnit K (s 0) ^ e₂ * s 1 ^ f₂)
        = (sqrtUnit K (s 0) ^ e₁ * sqrtUnit K (s 0) ^ e₂) * (s 1 ^ f₁ * s 1 ^ f₂) :=
          mul_mul_mul_comm _ _ _ _
    _ = sqrtUnit K (s 0) ^ (e₁ + e₂) * s 1 ^ (f₁ + f₂) := by rw [← zpow_add, ← zpow_add]
    _ = (sqrtUnit K (s 0) ^ (2 : ℤ)) ^ d₀ * s 1 ^ (f₁ + f₂) := by rw [hd₀, zpow_mul]
    _ = s 0 ^ d₀ * s 1 ^ (f₁ + f₂) := by
          rw [show (sqrtUnit K (s 0)) ^ (2 : ℤ) = (sqrtUnit K (s 0)) ^ (2 : ℕ) from rfl,
            sqrtUnit_sq]

/-- Explicit rank-2 maximal torus of `G = (SL₂ × SL₂) / μ₂^diag`, with coordinates
`s₀ = t₀²` and `s₁ = t₀ t₁`. -/
def T_G : (group K).Torus 2 where
  τ := torusHomG K
  closed := by
    rw [torusHomG_range]
    exact (pointsIso K).closed (T_S2 K).closed
  regular a := by
    induction a using q_induction K with
    | gen_case g₁ g₂ =>
      rcases torusHomG_eval_q_char K g₁ g₂ with h0 | ⟨d, hd⟩
      · exact ⟨∅, 0, fun s => by rw [h0, Finset.sum_empty]⟩
      · exact ⟨{d}, fun _ => 1, fun s => by rw [Finset.sum_singleton, one_mul, hd]⟩
    | scalar r =>
      refine ⟨{0}, fun _ => r, fun s => ?_⟩
      rw [Finset.sum_singleton, character_zero, Units.val_one, mul_one]
      exact (torusHomG K s).eval.commutes r
    | add u v hu hv =>
      obtain ⟨S₁, c₁, h₁⟩ := hu
      obtain ⟨S₂, c₂, h₂⟩ := hv
      classical
      refine ⟨S₁ ∪ S₂, fun i => (if i ∈ S₁ then c₁ i else 0) + (if i ∈ S₂ then c₂ i else 0),
        fun s => ?_⟩
      rw [map_add, h₁, h₂]
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      congr 1
      · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]
      · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]
    | mul u v hu hv =>
      obtain ⟨S₁, c₁, h₁⟩ := hu
      obtain ⟨S₂, c₂, h₂⟩ := hv
      classical
      let S := S₁.biUnion fun i => S₂.image (i + ·)
      let c (k : Lattice 2) : K := ∑ i ∈ S₁, ∑ j ∈ S₂, if i + j = k then c₁ i * c₂ j else 0
      refine ⟨S, c, fun s => ?_⟩
      rw [map_mul, h₁, h₂, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      calc
        ∑ i ∈ S₁, ∑ j ∈ S₂, c₁ i * (character i s : K) * (c₂ j * (character j s : K))
            = ∑ i ∈ S₁, ∑ j ∈ S₂, ∑ k ∈ S,
                (if i + j = k then c₁ i * c₂ j else 0) * (character k s : K) := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          have hmem : i + j ∈ S := Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
          rw [Finset.sum_eq_single (i + j) (fun k _ hne => by rw [ite_eq_right (Ne.symm hne), zero_mul])
            (fun h => absurd hmem h), ite_eq_left rfl, character_add, Units.val_mul]
          ring
        _ = ∑ i ∈ S₁, ∑ k ∈ S, ∑ j ∈ S₂,
                (if i + j = k then c₁ i * c₂ j else 0) * (character k s : K) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k ∈ S, c k * (character k s : K) := by
          simp_rw [c, Finset.sum_mul]
          exact Finset.sum_comm
  coordinates i := by
    fin_cases i
    · refine ⟨q K (0, (1, 1)) (0, (1, 1)), fun s => ?_⟩
      change ((projection K).point ((T_S2 K).τ (liftTorusG K s))).eval (q K (0, (1, 1)) (0, (1, 1))) =
        (s 0 : K)
      have h0 : ((T_S2 K).τ (liftTorusG K s)).eval (gen K (0, (1, 1))) = (sqrtUnit K (s 0) : Kˣ) :=
        T_S2_eval_gen K (liftTorusG K s) (0, (1, 1))
      rw [point_q, h0, ← pow_two, ← Units.val_pow_eq_pow_val, sqrtUnit_sq]
    · refine ⟨q K (0, (1, 1)) (1, (1, 1)), fun s => ?_⟩
      change ((projection K).point ((T_S2 K).τ (liftTorusG K s))).eval (q K (0, (1, 1)) (1, (1, 1))) =
        (s 1 : K)
      have h0 : ((T_S2 K).τ (liftTorusG K s)).eval (gen K (0, (1, 1))) = (sqrtUnit K (s 0) : Kˣ) :=
        T_S2_eval_gen K (liftTorusG K s) (0, (1, 1))
      have h1 : ((T_S2 K).τ (liftTorusG K s)).eval (gen K (1, (1, 1))) =
          (s 1 * (sqrtUnit K (s 0))⁻¹ : Kˣ) :=
        T_S2_eval_gen K (liftTorusG K s) (1, (1, 1))
      rw [point_q, h0, h1, Units.val_mul, mul_left_comm, Units.mul_inv, mul_one]

/-- Explicit matched rank-2 flag for `G = (SL₂ × SL₂) / μ₂^diag`. -/
def flagG : (group K).Flag where
  rank := 2
  T := T_G K
  maximal := by
    let := finite_type_S2 K
    intro l S hS
    exact (pointsIso K).maximal ((S2 K).separating_of_smooth (reductiveS2 K).smooth)
      (T := T_S2 K) (R := T_G K) (T_S2_maximal K) (torusHomG_range K) S hS
  plus := (pointsIso K).sub (plus_S2 K)
  minus := (pointsIso K).sub (minus_S2 K)
  positive := (pointsIso K).borel (plus_S2_borel K)
  negative := (pointsIso K).borel (minus_S2_borel K)
  opposite := by
    ext x
    obtain ⟨y, rfl⟩ := (pointsIso K).e.surjective x
    change ((pointsIso K).e y ∈ Subgroup.map (pointsIso K).e.toMonoidHom (plus_S2 K) ∧
        (pointsIso K).e y ∈ Subgroup.map (pointsIso K).e.toMonoidHom (minus_S2 K)) ↔
        (pointsIso K).e y ∈ (torusHomG K).range
    rw [torusHomG_range]
    change ((pointsIso K).e y ∈ Subgroup.map (pointsIso K).e.toMonoidHom (plus_S2 K) ∧
        (pointsIso K).e y ∈ Subgroup.map (pointsIso K).e.toMonoidHom (minus_S2 K)) ↔
        (pointsIso K).e y ∈ Subgroup.map (pointsIso K).e.toMonoidHom (T_S2 K).τ.range
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, Subgroup.mem_map_equiv,
      MulEquiv.symm_apply_apply]
    exact Set.ext_iff.mp (congrArg SetLike.coe (flagS2 K).opposite) y

private theorem tangent_conj_comm (g : (S2 K).Point K) (v : (S2 K).lie) :
    (conjugate ((projection K).point g)).tangent ((projection K).tangent v) =
      (projection K).tangent ((conjugate g).tangent v) := by
  let := finite_type_S2 K
  apply Subtype.ext; apply Dual.ext; intro a
  rw [Hom.tangent_apply, Hom.tangent_apply, Hom.tangent_apply, Hom.tangent_apply]
  apply congrArg v.val.lin
  apply (S2 K).separating_of_smooth (reductiveS2 K).smooth
  intro y
  rw [← Hom.point_eval, ← Hom.point_eval, ← Hom.point_eval, ← Hom.point_eval,
    conjugate_at, conjugate_at, map_mul, map_mul, map_inv]

private def rootWeightG (g : GenIdx) : Lattice 2 :=
  match g with
  | (0, (0, 1)) => ![-1, 0]
  | (0, (1, 0)) => ![1, 0]
  | (1, (0, 1)) => ![1, -2]
  | (1, (1, 0)) => ![-1, 2]
  | _ => 0

private theorem conj_T_G_q (s : TorusPoints K 2) (g₁ g₂ : GenIdx) :
    (conjugate ((T_G K).τ s)⁻¹).pull (q K g₁ g₂) =
      (character (rootWeightG g₁ + rootWeightG g₂) s : K) • q K g₁ g₂ := by
  apply incl_injective K
  have hcomm (z : Coord K) :
      incl K ((conjugate ((T_G K).τ s)⁻¹).pull z) =
        (conjugate ((T_S2 K).τ (liftTorusG K s))⁻¹).pull (incl K z) := by
    let := finite_type_S2 K
    apply (S2 K).separating_of_smooth (reductiveS2 K).smooth
    intro x
    change ((projection K).point x).eval _ = _
    rw [← Hom.point_eval, ← Hom.point_eval, conjugate_at, conjugate_at, inv_inv, inv_inv]
    change ((projection K).point ((T_S2 K).τ (liftTorusG K s)) * (projection K).point x *
        ((projection K).point ((T_S2 K).τ (liftTorusG K s)))⁻¹).eval z = _
    rw [← map_inv, ← map_mul, ← map_mul]
    rfl
  rw [hcomm, incl_q, map_mul, conj_T_S2_gen, conj_T_S2_gen, map_smul, incl_q,
    smul_mul_smul_comm]
  have hch (g : GenIdx) :
      (character (rootWeightS2 g) (liftTorusG K s) : K) = (character (rootWeightG g) s : K) := by
    have hsq : ((sqrtUnit K (s 0) : Kˣ) : K) ^ 2 = (s 0 : K) := by
      rw [← Units.val_pow_eq_pow_val, sqrtUnit_sq]
    have hcases : (rootWeightS2 g = 0 ∧ rootWeightG g = 0) ∨
        (rootWeightS2 g = ![-2, 0] ∧ rootWeightG g = ![-1, 0]) ∨
        (rootWeightS2 g = ![2, 0] ∧ rootWeightG g = ![1, 0]) ∨
        (rootWeightS2 g = ![0, -2] ∧ rootWeightG g = ![1, -2]) ∨
        (rootWeightS2 g = ![0, 2] ∧ rootWeightG g = ![-1, 2]) := by
      rcases g with ⟨k, ⟨i, j⟩⟩
      fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · simp
    · simp only [character_two', liftTorusG, Matrix.cons_val_zero, Matrix.cons_val_one,
        zpow_zero, Units.val_one, mul_one, zpow_neg, zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl,
        zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, hsq]
    · simp only [character_two', liftTorusG, Matrix.cons_val_zero, Matrix.cons_val_one,
        zpow_zero, Units.val_one, mul_one, zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl,
        zpow_natCast, Units.val_pow_eq_pow_val, hsq]
    · simp only [character_two', liftTorusG, Matrix.cons_val_zero, Matrix.cons_val_one,
        zpow_zero, Units.val_one, one_mul, zpow_neg, zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl,
        zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mul,
        inv_pow, mul_pow, hsq]
      rw [mul_inv, inv_inv, mul_comm]
    · simp only [character_two', liftTorusG, Matrix.cons_val_zero, Matrix.cons_val_one,
        zpow_zero, Units.val_one, one_mul, zpow_neg, zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl,
        zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mul,
        inv_pow, mul_pow, hsq]
      rw [mul_comm]
  rw [hch g₁, hch g₂, character_add, Units.val_mul]

omit [IsAlgClosed K] in
private theorem lie_vanish_m_sq (v : (group K).lie) {z : Coord K} (hz : z ∈ (group K).m ^ 2) :
    v.val.lin z = 0 := by
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun x y hx hy => by
    rw [map_add, hx, hy, add_zero])
  rw [(mem_lie _).mp v.prop, ((group K).mem_m _).mp ha, ((group K).mem_m _).mp hb,
    zero_mul, zero_mul, add_zero]

private theorem positiveRoot_G_iff (a : Lattice 2) :
    a ∈ ({![1, 0], ![-1, 2]} : Finset (Lattice 2)) ↔ (flagG K).PositiveRoot a := by
  have hchar_S2_G (s : TorusPoints K 2) :
      (character ![2, 0] (liftTorusG K s) : K) = (character ![1, 0] s : K) ∧
      (character ![0, 2] (liftTorusG K s) : K) = (character ![-1, 2] s : K) := by
    have hsq : ((sqrtUnit K (s 0) : Kˣ) : K) ^ 2 = (s 0 : K) := by
      rw [← Units.val_pow_eq_pow_val, sqrtUnit_sq]
    constructor
    · simp only [character_two', liftTorusG, Matrix.cons_val_zero, Matrix.cons_val_one,
        zpow_zero, Units.val_one, mul_one, zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl,
        zpow_natCast, Units.val_pow_eq_pow_val, hsq]
    · simp only [character_two', liftTorusG, Matrix.cons_val_zero, Matrix.cons_val_one,
        zpow_zero, Units.val_one, one_mul, zpow_neg, zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl,
        zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
        mul_pow, inv_pow, hsq]
      rw [mul_comm]
  constructor
  · intro ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · refine ⟨fun h => by have := congrFun h 0; change (1 : ℤ) = 0 at this; norm_num at this,
        (projection K).tangent (rootVec1 K), ?_, ?_, fun (s : TorusPoints K 2) => ?_⟩
      · intro z hz
        rw [Hom.tangent_apply]
        exact rootVec1_in_plus K (incl K z) fun y hy => hz _ ⟨y, hy, rfl⟩
      · intro h0
        have h1 := congrArg (fun w : (group K).lie => w.val.lin (q K (0, (0, 0)) (0, (1, 0)))) h0
        rw [Hom.tangent_apply, projection_pull, incl_q, (mem_lie _).mp (rootVec1 K).prop] at h1
        change (S2 K).ε (a1 K) * (rootVec1 K).val.lin (c1 K) +
          (S2 K).ε (c1 K) * (rootVec1 K).val.lin (a1 K) = 0 at h1
        rw [rootVec1_c1] at h1
        have he1 : (S2 K).ε (a1 K) = 1 := by
          change (S2 K).ε (SL2.a K ⊗ₜ[K] (1 : SL2.Coord K)) = 1
          rw [prodGroup_counit_tmul, SL2.ε_a, map_one, mul_one]
        have he2 : (S2 K).ε (c1 K) = 0 := by
          change (S2 K).ε (SL2.c K ⊗ₜ[K] (1 : SL2.Coord K)) = 0
          have hc : (SL2.group K).ε (SL2.c K) = 0 := ((SL2.group K).mem_m _).mp (SL2.off_mem K 1)
          rw [prodGroup_counit_tmul, hc, zero_mul]
        rw [he1, he2, one_mul, zero_mul, add_zero] at h1
        exact one_ne_zero h1
      · change (conjugate ((projection K).point ((T_S2 K).τ (liftTorusG K s)))⁻¹).tangent _ = _
        rw [← map_inv, tangent_conj_comm, rootVec1_weight, map_smul, (hchar_S2_G s).1]
        rfl
    · refine ⟨fun h => by have := congrFun h 1; change (2 : ℤ) = 0 at this; norm_num at this,
        (projection K).tangent (rootVec2 K), ?_, ?_, fun (s : TorusPoints K 2) => ?_⟩
      · intro z hz
        rw [Hom.tangent_apply]
        exact rootVec2_in_plus K (incl K z) fun y hy => hz _ ⟨y, hy, rfl⟩
      · intro h0
        have h1 := congrArg (fun w : (group K).lie => w.val.lin (q K (1, (0, 0)) (1, (1, 0)))) h0
        rw [Hom.tangent_apply, projection_pull, incl_q, (mem_lie _).mp (rootVec2 K).prop] at h1
        change (S2 K).ε (a2 K) * (rootVec2 K).val.lin (c2 K) +
          (S2 K).ε (c2 K) * (rootVec2 K).val.lin (a2 K) = 0 at h1
        rw [rootVec2_c2] at h1
        have he1 : (S2 K).ε (a2 K) = 1 := by
          change (S2 K).ε ((1 : SL2.Coord K) ⊗ₜ[K] SL2.a K) = 1
          rw [prodGroup_counit_tmul, SL2.ε_a, map_one, mul_one]
        have he2 : (S2 K).ε (c2 K) = 0 := by
          change (S2 K).ε ((1 : SL2.Coord K) ⊗ₜ[K] SL2.c K) = 0
          have hc : (SL2.group K).ε (SL2.c K) = 0 := ((SL2.group K).mem_m _).mp (SL2.off_mem K 1)
          rw [prodGroup_counit_tmul, hc, mul_zero]
        rw [he1, he2, one_mul, zero_mul, add_zero] at h1
        exact one_ne_zero h1
      · change (conjugate ((projection K).point ((T_S2 K).τ (liftTorusG K s)))⁻¹).tangent _ = _
        rw [← map_inv, tangent_conj_comm, rootVec2_weight, map_smul, (hchar_S2_G s).2]
        rfl
  · rintro ⟨ha0, v, hv_plus, hv0, hv_wt⟩
    by_cases h1 : a = ![1, 0]
    · rw [h1]; exact Finset.mem_insert_self _ _
    by_cases h2 : a = ![-1, 2]
    · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exfalso
    have hvan (g₁ g₂ : GenIdx) (hne : a ≠ rootWeightG g₁ + rootWeightG g₂) :
        v.val.lin (q K g₁ g₂) = 0 := by
      obtain ⟨s, hs⟩ := Lattice.separate (K := K) hne
      have e := congrArg (fun w : (group K).lie => w.val.lin (q K g₁ g₂)) (hv_wt s)
      change ((conjugate ((T_G K).τ s)⁻¹).tangent v).val.lin (q K g₁ g₂) =
        (character a s : K) * v.val.lin (q K g₁ g₂) at e
      rw [Hom.tangent_apply, conj_T_G_q, map_smul, smul_eq_mul] at e
      have hsub : ((character a s : K) - (character (rootWeightG g₁ + rootWeightG g₂) s : K)) *
          v.val.lin (q K g₁ g₂) = 0 := by
        rw [sub_mul, ← e, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h => hs (Units.ext h))
    have hzero_b (g₁ g₂ : GenIdx) (hb : g₁.2 = (0, 1) ∨ g₂.2 = (0, 1)) :
        v.val.lin (q K g₁ g₂) = 0 := by
      apply hv_plus
      rintro _ ⟨y, hy, rfl⟩
      change ((projection K).point y).eval (q K g₁ g₂) = 0
      rw [point_q]
      have hby : ∀ k : Fin 2, y.eval (gen K (k, (0, 1))) = 0 := fun k => by
        fin_cases k
        · exact ((mem_plus_S2_iff K y).mp hy).1
        · exact ((mem_plus_S2_iff K y).mp hy).2
      rcases hb with h | h
      · rw [show g₁ = (g₁.1, (0, 1)) from Prod.ext rfl h, hby, zero_mul]
      · rw [show g₂ = (g₂.1, (0, 1)) from Prod.ext rfl h, hby, mul_zero]
    have hzero_cc (g₁ g₂ : GenIdx) (hc1 : g₁.2 = (1, 0)) (hc2 : g₂.2 = (1, 0)) :
        v.val.lin (q K g₁ g₂) = 0 := by
      let i₁ : Fin 4 := if g₁.1 = 0 then 1 else 3
      let i₂ : Fin 4 := if g₂.1 = 0 then 1 else 3
      have hg1 : g₁ = offIdx i₁ := by
        rcases g₁ with ⟨k, ij⟩; dsimp only at hc1; subst hc1; fin_cases k <;> rfl
      have hg2 : g₂ = offIdx i₂ := by
        rcases g₂ with ⟨k, ij⟩; dsimp only at hc2; subst hc2; fin_cases k <;> rfl
      rw [hg1, hg2]
      exact lie_vanish_m_sq K v (by
        let ia1 : GenIdx := (0, (0, 0))
        let ib1 : GenIdx := (0, (0, 1))
        let ic1 : GenIdx := (0, (1, 0))
        let ie1 : GenIdx := (0, (1, 1))
        have heq : q K (offIdx i₁) (offIdx i₂) =
            q K ia1 (offIdx i₁) * q K ie1 (offIdx i₂) -
            q K ib1 (offIdx i₁) * q K ic1 (offIdx i₂) := by
          apply incl_injective K
          rw [map_sub, map_mul, map_mul, incl_q, incl_q, incl_q, incl_q, incl_q]
          have hcalc : gen K ia1 * gen K (offIdx i₁) * (gen K ie1 * gen K (offIdx i₂)) -
              gen K ib1 * gen K (offIdx i₁) * (gen K ic1 * gen K (offIdx i₂)) =
              (a1 K * e1 K - b1 K * c1 K) * (gen K (offIdx i₁) * gen K (offIdx i₂)) := by
            change (a1 K * gen K (offIdx i₁)) * (e1 K * gen K (offIdx i₂)) -
                (b1 K * gen K (offIdx i₁)) * (c1 K * gen K (offIdx i₂)) = _
            ring
          rw [hcalc, det1 K]; ring
        have hmem (g : GenIdx) (i : Fin 4) : q K g (offIdx i) ∈ (group K).m := by
          rw [(group K).mem_m, counit_q]
          have : (S2 K).ε (gen K (offIdx i)) = 0 := by
            rw [← bcS2_X]; exact ((S2 K).mem_m _).mp (bcS2_origin K (MvPolynomial.X i) (Local.X_origin i))
          rw [this, mul_zero]
        rw [heq, pow_two]
        exact Ideal.sub_mem _
          (Ideal.mul_mem_mul (hmem ia1 i₁) (hmem ie1 i₂))
          (Ideal.mul_mem_mul (hmem ib1 i₁) (hmem ic1 i₂)))
    have hall (g₁ g₂ : GenIdx) : v.val.lin (q K g₁ g₂) = 0 := by
      by_cases hb : g₁.2 = (0, 1) ∨ g₂.2 = (0, 1)
      · exact hzero_b g₁ g₂ hb
      push Not at hb
      by_cases hc : g₁.2 = (1, 0) ∧ g₂.2 = (1, 0)
      · exact hzero_cc g₁ g₂ hc.1 hc.2
      apply hvan g₁ g₂
      have hcase (g : GenIdx) (hnb : g.2 ≠ (0, 1)) :
          (g.2 = (1, 0) ∧ (rootWeightG g = ![1, 0] ∨ rootWeightG g = ![-1, 2])) ∨
          (g.2 ≠ (1, 0) ∧ rootWeightG g = 0) := by
        rcases g with ⟨k, ⟨i, j⟩⟩
        fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [rootWeightG] at hnb ⊢
      rcases hcase g₁ hb.1 with ⟨hc1, hw1⟩ | ⟨_, hw1⟩ <;>
      rcases hcase g₂ hb.2 with ⟨hc2, hw2⟩ | ⟨_, hw2⟩
      · exact absurd ⟨hc1, hc2⟩ hc
      · rw [hw2, add_zero]; rcases hw1 with hw1 | hw1 <;> rw [hw1] <;> assumption
      · rw [hw1, zero_add]; rcases hw2 with hw2 | hw2 <;> rw [hw2] <;> assumption
      · rw [hw1, hw2, add_zero]; exact ha0
    apply hv0
    apply Subtype.ext; apply Dual.ext; intro z
    change v.val.lin z = 0
    induction z using q_induction K with
    | gen_case g₁ g₂ => exact hall g₁ g₂
    | scalar r =>
      have h0 : algebraMap K (Coord K) r = r • (1 : Coord K) := Algebra.algebraMap_eq_smul_one r
      rw [h0, map_smul]
      have h1 : v.val.lin (1 * 1) = (group K).ε 1 * v.val.lin 1 + (group K).ε 1 * v.val.lin 1 :=
        (mem_lie _).mp v.prop 1 1
      rw [one_mul, map_one (group K).ε, one_mul, CharTwo.add_self_eq_zero] at h1
      rw [h1, smul_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y hx hy => rw [(mem_lie _).mp v.prop, hx, hy, mul_zero, mul_zero, add_zero]

private def corootG (a : Lattice 2) : Lattice 2 :=
  if a 0 = 1 then ![2, 1] else ![0, 1]

private theorem cascade_G :
    Cascade corootG ({![1, 0], ![-1, 2]} : Finset (Lattice 2)) {![1, 0], ![-1, 2]} := by
  have hfilt1 : ({![1, 0], ![-1, 2]} : Finset (Lattice 2)).filter
      (fun b => pair b (corootG ![1, 0]) = 0) = {![-1, 2]} := by decide
  have hfilt2 : ({![-1, 2]} : Finset (Lattice 2)).filter
      (fun b => pair b (corootG ![-1, 2]) = 0) = ∅ := by decide
  have hhigh1 : Highest ({![1, 0], ![-1, 2]} : Finset (Lattice 2)) ![1, 0] := by
    refine ⟨Finset.mem_insert_self _ _, fun b hb hcl => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · rfl
    · exfalso
      have hnonneg : ∀ x ∈ AddSubmonoid.closure
          (({![1, 0], ![-1, 2]} : Finset (Lattice 2)) : Set (Lattice 2)),
          0 ≤ pair x ![2, 1] := by
        intro x hx
        induction hx using AddSubmonoid.closure_induction with
        | mem y hy =>
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl <;> decide
        | zero => simp
        | add x y _ _ hx hy => rw [add_pair]; exact add_nonneg hx hy
      have h := hnonneg _ hcl
      have : pair ((![-1, 2] - ![1, 0] : Lattice 2)) ![2, 1] = -2 := by decide
      omega
  have hhigh2 : Highest ({![-1, 2]} : Finset (Lattice 2)) ![-1, 2] :=
    ⟨Finset.mem_singleton_self _, fun _ hb _ => Finset.mem_singleton.mp hb⟩
  exact Cascade.step hhigh1 (hfilt1 ▸ Cascade.step hhigh2 (hfilt2 ▸ Cascade.empty))

/-- Explicit root data for `flagG` on `G = (SL₂ × SL₂) / μ₂^diag`. -/
def dataG : (flagG K).Data where
  roots := {![1, 0], ![-1, 2]}
  positive := positiveRoot_G_iff K
  coroot := corootG
  reflection := by
    intro (a : Lattice 2) ha
    change a ∈ ({![1, 0], ![-1, 2]} : Finset (Lattice 2)) at ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · have hco : corootG ![1, 0] = ![2, 1] := by decide
      rw [hco]
      refine ⟨(by decide : pair (![1, 0] : Lattice 2) ![2, 1] = 2),
        (projection K).point ((pointsS2 K K).symm (weylW K, 1)), fun (s : TorusPoints K 2) => ?_⟩
      change _ * (projection K).point ((T_S2 K).τ (liftTorusG K s)) * _ =
        (projection K).point ((T_S2 K).τ (liftTorusG K _))
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      apply (pointsS2 K K).injective
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, T_S2_points, T_S2_points]
      apply Prod.ext
      · change (weylW K)⁻¹ * diagInv (sqrtUnit K (s 0)) * weylW K =
          diagInv (sqrtUnit K (s 0 * ((character ![1, 0] s) ^ (2 : ℤ))⁻¹))
        rw [weylW_inv, weylW_conj_diagInv]
        congr 1
        apply unit_sq_inj K
        rw [sqrtUnit_sq, inv_pow, sqrtUnit_sq]
        apply Units.ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
          character_two']
        simp; field_simp
      · change (1 : SL2.Mat K)⁻¹ * diagInv (s 1 * (sqrtUnit K (s 0))⁻¹) * 1 =
          diagInv ((s 1 * ((character ![1, 0] s) ^ (1 : ℤ))⁻¹) *
            (sqrtUnit K (s 0 * ((character ![1, 0] s) ^ (2 : ℤ))⁻¹))⁻¹)
        rw [inv_one, one_mul, mul_one]
        congr 1
        have hsqrt : sqrtUnit K (s 0 * ((character ![1, 0] s) ^ (2 : ℤ))⁻¹) =
            (sqrtUnit K (s 0))⁻¹ := by
          apply unit_sq_inj K
          rw [sqrtUnit_sq, inv_pow, sqrtUnit_sq]
          apply Units.ext
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
            character_two']
          simp; field_simp
        rw [hsqrt, inv_inv]
        apply Units.ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, zpow_one, character_two',
          zpow_zero, Units.val_one, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq : (sqrtUnit K (s 0) : K) ^ 2 = (s 0 : K) := by
          rw [← Units.val_pow_eq_pow_val, sqrtUnit_sq]
        have hs0 : (s 0 : K) ≠ 0 := (s 0).ne_zero
        have hu : (sqrtUnit K (s 0) : K) ≠ 0 := (sqrtUnit K (s 0)).ne_zero
        field_simp [hs0, hu]; exact hsq.symm
    · have hco : corootG ![-1, 2] = ![0, 1] := by decide
      rw [hco]
      refine ⟨(by decide : pair (![-1, 2] : Lattice 2) ![0, 1] = 2),
        (projection K).point ((pointsS2 K K).symm (1, weylW K)), fun (s : TorusPoints K 2) => ?_⟩
      change _ * (projection K).point ((T_S2 K).τ (liftTorusG K s)) * _ =
        (projection K).point ((T_S2 K).τ (liftTorusG K _))
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      apply (pointsS2 K K).injective
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, T_S2_points, T_S2_points]
      apply Prod.ext
      · change (1 : SL2.Mat K)⁻¹ * diagInv (sqrtUnit K (s 0)) * 1 =
          diagInv (sqrtUnit K (s 0 * ((character ![-1, 2] s) ^ (0 : ℤ))⁻¹))
        simp
      · change (weylW K)⁻¹ * diagInv (s 1 * (sqrtUnit K (s 0))⁻¹) * weylW K =
          diagInv ((s 1 * ((character ![-1, 2] s) ^ (1 : ℤ))⁻¹) *
            (sqrtUnit K (s 0 * ((character ![-1, 2] s) ^ (0 : ℤ))⁻¹))⁻¹)
        rw [weylW_inv, weylW_conj_diagInv]
        congr 1
        apply Units.ext
        have hsq : (sqrtUnit K (s 0) : K) ^ 2 = (s 0 : K) := by
          rw [← Units.val_pow_eq_pow_val, sqrtUnit_sq]
        simp only [zpow_zero, inv_one, mul_one, zpow_one, Units.val_inv_eq_inv_val,
          Units.val_mul, character_two', zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl,
          zpow_natCast, Units.val_pow_eq_pow_val, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hs0 : (s 0 : K) ≠ 0 := (s 0).ne_zero
        have hs1 : (s 1 : K) ≠ 0 := (s 1).ne_zero
        have hu : (sqrtUnit K (s 0) : K) ≠ 0 := (sqrtUnit K (s 0)).ne_zero
        field_simp [hs0, hs1, hu]; exact hsq
  w₀ := negEquiv 2
  longest := by
    let n₀ : (S2 K).Point K := (pointsS2 K K).symm (weylW K, weylW K)
    refine ⟨(projection K).point n₀, fun g => ?_, fun (s : TorusPoints K 2) => ?_⟩
    · obtain ⟨x, rfl⟩ := (point_bijective K K).2 g
      have hconj : ((projection K).point n₀)⁻¹ * (projection K).point x * (projection K).point n₀ =
          (projection K).point (n₀⁻¹ * x * n₀) := by
        rw [← map_inv, ← map_mul, ← map_mul]
      rw [hconj]
      change (pointsIso K).e x ∈ (plus_S2 K).map (pointsIso K).e.toMonoidHom ↔
        (pointsIso K).e (n₀⁻¹ * x * n₀) ∈ (minus_S2 K).map (pointsIso K).e.toMonoidHom
      rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply,
        MulEquiv.symm_apply_apply]
      have hconjS2 : pointsS2 K K (n₀⁻¹ * x * n₀) =
          (weylW K * (pointsS2 K K x).1 * weylW K, weylW K * (pointsS2 K K x).2 * weylW K) := by
        rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
        apply Prod.ext <;> simp [weylW_inv]
      have h1 (m : SL2.Mat K) : weylW K * m * weylW K ∈ upperSub K ↔ m ∈ lowerSub K := by
        rw [← weylW_conj_lowerSub, weylW_conj_inv]
      constructor
      · rintro ⟨⟨m₁, m₂⟩, ⟨hm1, hm2⟩, rfl⟩
        refine ⟨(weylW K * m₁ * weylW K, weylW K * m₂ * weylW K),
          ⟨(h1 m₁).mpr hm1, (h1 m₂).mpr hm2⟩, (pointsS2 K K).injective ?_⟩
        change pointsS2 K K ((pointsS2 K K).symm _) = pointsS2 K K _
        rw [MulEquiv.apply_symm_apply, hconjS2]
        change _ = (weylW K * (pointsS2 K K ((pointsS2 K K).symm (m₁, m₂))).1 * weylW K,
          weylW K * (pointsS2 K K ((pointsS2 K K).symm (m₁, m₂))).2 * weylW K)
        rw [MulEquiv.apply_symm_apply]
      · rintro ⟨⟨m₁, m₂⟩, ⟨hm1, hm2⟩, he⟩
        have he' := congrArg (pointsS2 K K) he
        change pointsS2 K K ((pointsS2 K K).symm (m₁, m₂)) = _ at he'
        rw [MulEquiv.apply_symm_apply, hconjS2] at he'
        have he1 : m₁ = weylW K * (pointsS2 K K x).1 * weylW K := congrArg Prod.fst he'
        have he2 : m₂ = weylW K * (pointsS2 K K x).2 * weylW K := congrArg Prod.snd he'
        exact ⟨pointsS2 K K x, ⟨(h1 _).mp (he1 ▸ hm1),
          (h1 _).mp (he2 ▸ hm2)⟩, (pointsS2 K K).symm_apply_apply x⟩
    · refine ⟨s⁻¹, ?_, fun (a : Lattice 2) => by
        change character (-a) s = character a s⁻¹; rw [character_neg, character_inv]⟩
      change ((projection K).point n₀)⁻¹ * (projection K).point ((T_S2 K).τ (liftTorusG K s)) *
          (projection K).point n₀ = (projection K).point ((T_S2 K).τ (liftTorusG K s⁻¹))
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      apply (pointsS2 K K).injective
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, T_S2_points, T_S2_points]
      have hinv_lift : liftTorusG K s⁻¹ = (liftTorusG K s)⁻¹ := by
        apply mul_right_cancel (b := liftTorusG K s)
        rw [← liftTorusG_mul, inv_mul_cancel, inv_mul_cancel, liftTorusG_one]
      rw [hinv_lift]
      apply Prod.ext <;> simp [weylW_inv, weylW_conj_diagInv]
  cascade := {![1, 0], ![-1, 2]}
  recursion := cascade_G

theorem dataG_coroot_10 : (dataG K).coroot ![1, 0] = ![2, 1] := by
  show corootG ![1, 0] = ![2, 1]; decide

theorem dataG_coroot_neg12 : (dataG K).coroot ![-1, 2] = ![0, 1] := by
  show corootG ![-1, 2] = ![0, 1]; decide

end FlagG

section FlagAdj

private def liftTorusAdj (r : TorusPoints K 2) : TorusPoints K 2 :=
  ![sqrtUnit K (r 0), sqrtUnit K (r 1)]

private theorem liftTorusAdj_one : liftTorusAdj K 1 = 1 := by
  funext i; fin_cases i <;> simp [liftTorusAdj, sqrtUnit_one]

private theorem liftTorusAdj_mul (r₁ r₂ : TorusPoints K 2) :
    liftTorusAdj K (r₁ * r₂) = liftTorusAdj K r₁ * liftTorusAdj K r₂ := by
  funext i; fin_cases i <;> exact sqrtUnit_mul K _ _

private theorem liftTorusAdj_of_G (s : TorusPoints K 2) :
    liftTorusAdj K ![s 0, (s 0)⁻¹ * s 1 ^ 2] = liftTorusG K s := by
  funext i; fin_cases i
  · rfl
  · apply unit_sq_inj K
    change (sqrtUnit K ((s 0)⁻¹ * s 1 ^ 2)) ^ 2 = (s 1 * (sqrtUnit K (s 0))⁻¹) ^ 2
    rw [sqrtUnit_sq, mul_pow, inv_pow, sqrtUnit_sq, mul_comm]

private def torusHomAdj : TorusPoints K 2 →* (Adj K).Point K where
  toFun r := (adjProj K).point ((T_S2 K).τ (liftTorusAdj K r))
  map_one' := by rw [liftTorusAdj_one, map_one, map_one]
  map_mul' r₁ r₂ := by rw [liftTorusAdj_mul, map_mul, map_mul]

theorem torusHomAdj_of_G (s : TorusPoints K 2) :
    torusHomAdj K ![s 0, (s 0)⁻¹ * s 1 ^ 2] = (toAdj K).point ((flagG K).T.τ s) := by
  change (adjProj K).point ((T_S2 K).τ (liftTorusAdj K ![s 0, (s 0)⁻¹ * s 1 ^ 2])) =
    ((toAdj K).comp (projection K)).point ((T_S2 K).τ (liftTorusG K s))
  rw [liftTorusAdj_of_G, toAdj_comp_projection]

private theorem torusHomAdj_range :
    (torusHomAdj K).range = (pointsIsoAdj K).sub (T_S2 K).τ.range := by
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨(T_S2 K).τ (liftTorusAdj K r), ⟨liftTorusAdj K r, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨![t 0 ^ 2, t 1 ^ 2], ?_⟩
    change (adjProj K).point ((T_S2 K).τ (liftTorusAdj K ![t 0 ^ 2, t 1 ^ 2])) = _
    congr 2; funext i; fin_cases i <;> exact sqrtUnit_sq_self K _

/-- Explicit rank-2 maximal torus of `PGL₂ × PGL₂`, with coordinates `r₀ = t₀²`, `r₁ = t₁²`. -/
def T_Adj : (Adj K).Torus 2 where
  τ := torusHomAdj K
  closed := by
    rw [torusHomAdj_range]
    exact (pointsIsoAdj K).closed (T_S2 K).closed
  regular a := by
    induction a using TensorProduct.inductionOn with
    | add u v hu hv =>
      obtain ⟨S₁, c₁, h₁⟩ := hu
      obtain ⟨S₂, c₂, h₂⟩ := hv
      classical
      refine ⟨S₁ ∪ S₂, fun i => (if i ∈ S₁ then c₁ i else 0) + (if i ∈ S₂ then c₂ i else 0),
        fun r => ?_⟩
      rw [map_add, h₁, h₂]
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      congr 1
      · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]
      · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]
    | tmul b₁ b₂ =>
      have hfactor (b : PGL2.B K) :
          ∃ (S : Finset ℤ) (c : ℤ → K), ∀ u : Kˣ,
            ((PGL2.projection K).point ((SL2.points K K).symm (diagInv (sqrtUnit K u)))).eval b =
              ∑ d ∈ S, c d * ((u ^ d : Kˣ) : K) := by
        induction b using PGL2.q_induction K with
        | gen i j =>
          have he (u : Kˣ) :
              ((PGL2.projection K).point ((SL2.points K K).symm (diagInv (sqrtUnit K u)))).eval
                (PGL2.q K i j) =
                (diagInv (sqrtUnit K u)) i.1 i.2 * (diagInv (sqrtUnit K u)) j.1 j.2 := by
            rw [PGL2.point_q]
            have hp (p : SL2.Index) :
                ((SL2.points K K).symm (diagInv (sqrtUnit K u))).eval (PGL2.x K p) =
                  (diagInv (sqrtUnit K u)) p.1 p.2 := by
              have e := SL2.points_entry K ((SL2.points K K).symm (diagInv (sqrtUnit K u))) p.1 p.2
              rw [MulEquiv.apply_symm_apply] at e; exact e.symm
            rw [hp, hp]
          rcases i with ⟨i₁, i₂⟩; rcases j with ⟨j₁, j₂⟩
          fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂
          · refine ⟨{-1}, fun _ => 1, fun u => ?_⟩
            rw [he, Finset.sum_singleton, one_mul]; simp [diagInv, SL2.matrix, ← pow_two,
              ← Units.val_pow_eq_pow_val, inv_pow, sqrtUnit_sq]
          · exact ⟨∅, 0, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · exact ⟨∅, 0, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · exact ⟨{0}, fun _ => 1, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · exact ⟨∅, 0, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · exact ⟨∅, 0, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · exact ⟨∅, 0, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · exact ⟨∅, 0, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · exact ⟨∅, 0, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · exact ⟨∅, 0, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · exact ⟨∅, 0, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · exact ⟨∅, 0, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · exact ⟨{0}, fun _ => 1, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · exact ⟨∅, 0, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · exact ⟨∅, 0, fun u => by rw [he]; simp [diagInv, SL2.matrix]⟩
          · refine ⟨{1}, fun _ => 1, fun u => ?_⟩
            rw [he, Finset.sum_singleton, one_mul]; simp [diagInv, SL2.matrix, ← pow_two,
              ← Units.val_pow_eq_pow_val, sqrtUnit_sq]
        | scalar r =>
          exact ⟨{0}, fun _ => r, fun u => by
            rw [Finset.sum_singleton, zpow_zero, Units.val_one, mul_one]; exact AlgHom.commutes _ r⟩
        | add x y hx hy =>
          obtain ⟨S₁, c₁, h₁⟩ := hx; obtain ⟨S₂, c₂, h₂⟩ := hy
          classical
          refine ⟨S₁ ∪ S₂, fun d => (if d ∈ S₁ then c₁ d else 0) + (if d ∈ S₂ then c₂ d else 0),
            fun u => ?_⟩
          rw [map_add, h₁, h₂]
          simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
          congr 1
          · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]
          · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]
        | mul x y hx hy =>
          obtain ⟨S₁, c₁, h₁⟩ := hx; obtain ⟨S₂, c₂, h₂⟩ := hy
          classical
          let S := S₁.biUnion fun i => S₂.image (i + ·)
          let c (m : ℤ) : K := ∑ i ∈ S₁, ∑ j ∈ S₂, if i + j = m then c₁ i * c₂ j else 0
          refine ⟨S, c, fun u => ?_⟩
          rw [map_mul, h₁, h₂, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          calc
            ∑ i ∈ S₁, ∑ j ∈ S₂, c₁ i * ((u ^ i : Kˣ) : K) * (c₂ j * ((u ^ j : Kˣ) : K))
                = ∑ i ∈ S₁, ∑ j ∈ S₂, ∑ m ∈ S,
                    (if i + j = m then c₁ i * c₂ j else 0) * ((u ^ m : Kˣ) : K) := by
              refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
              have hmem : i + j ∈ S :=
                Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
              rw [Finset.sum_eq_single (i + j)
                  (fun m _ hne => by rw [ite_eq_right (Ne.symm hne), zero_mul])
                  (fun h => absurd hmem h), ite_eq_left rfl, zpow_add, Units.val_mul]
              ring
            _ = ∑ i ∈ S₁, ∑ m ∈ S, ∑ j ∈ S₂,
                    (if i + j = m then c₁ i * c₂ j else 0) * ((u ^ m : Kˣ) : K) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ m ∈ S, c m * ((u ^ m : Kˣ) : K) := by
              simp_rw [c, Finset.sum_mul]
              exact Finset.sum_comm
      obtain ⟨S₁, c₁, h₁⟩ := hfactor b₁
      obtain ⟨S₂, c₂, h₂⟩ := hfactor b₂
      classical
      let emb : ℤ × ℤ → Lattice 2 := fun p => ![p.1, p.2]
      have hemb_inj : Function.Injective emb := fun p q h =>
        Prod.ext (congrFun h 0) (congrFun h 1)
      refine ⟨(S₁ ×ˢ S₂).image emb, fun v => c₁ (v 0) * c₂ (v 1), fun r => ?_⟩
      have heval : (torusHomAdj K r).eval (b₁ ⊗ₜ[K] b₂) =
          ((PGL2.projection K).point ((SL2.points K K).symm (diagInv (sqrtUnit K (r 0))))).eval b₁ *
          ((PGL2.projection K).point ((SL2.points K K).symm (diagInv (sqrtUnit K (r 1))))).eval b₂ := by
        rw [prodPoints_eval_tmul]
        have h1 := prodHom_point (PGL2.projection K) (PGL2.projection K) ((T_S2 K).τ (liftTorusAdj K r))
        change ((prodPoints (PGL2.group K) (PGL2.group K) K
            ((adjProj K).point ((T_S2 K).τ (liftTorusAdj K r)))).1.eval b₁) *
          ((prodPoints (PGL2.group K) (PGL2.group K) K
            ((adjProj K).point ((T_S2 K).τ (liftTorusAdj K r)))).2.eval b₂) = _
        rw [adjProj, h1]
        have hp1 : (prodPoints (SL2.group K) (SL2.group K) K ((T_S2 K).τ (liftTorusAdj K r))).1 =
            (SL2.points K K).symm (diagInv (sqrtUnit K (r 0))) := by
          apply (SL2.points K K).injective; rw [MulEquiv.apply_symm_apply]
          exact congrArg Prod.fst (T_S2_points K (liftTorusAdj K r))
        have hp2 : (prodPoints (SL2.group K) (SL2.group K) K ((T_S2 K).τ (liftTorusAdj K r))).2 =
            (SL2.points K K).symm (diagInv (sqrtUnit K (r 1))) := by
          apply (SL2.points K K).injective; rw [MulEquiv.apply_symm_apply]
          exact congrArg Prod.snd (T_S2_points K (liftTorusAdj K r))
        rw [hp1, hp2]
      rw [heval, h₁, h₂, Finset.sum_image (fun _ _ _ _ h => hemb_inj h), Finset.sum_product,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      simp only [emb, character_two', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  coordinates i := by
    fin_cases i
    · refine ⟨PGL2.q K (1, 1) (1, 1) ⊗ₜ[K] (1 : PGL2.B K), fun r => ?_⟩
      change ((T_S2 K).τ (liftTorusAdj K r)).eval
        ((PGL2.incl K (PGL2.q K (1, 1) (1, 1))) ⊗ₜ[K] (1 : SL2.Coord K)) = (r 0 : K)
      have heq : (PGL2.incl K (PGL2.q K (1, 1) (1, 1))) ⊗ₜ[K] (1 : SL2.Coord K) =
          gen K (0, (1, 1)) * gen K (0, (1, 1)) := by
        rw [PGL2.incl_q]
        change (SL2.e K * SL2.e K) ⊗ₜ[K] (1 : SL2.Coord K) =
          (SL2.e K ⊗ₜ[K] (1 : SL2.Coord K)) * (SL2.e K ⊗ₜ[K] (1 : SL2.Coord K))
        rw [Algebra.TensorProduct.tmul_mul_tmul _ _ _ _, mul_one]
      have h0 : ((T_S2 K).τ (liftTorusAdj K r)).eval (gen K (0, (1, 1))) = (sqrtUnit K (r 0) : Kˣ) :=
        T_S2_eval_gen K (liftTorusAdj K r) (0, (1, 1))
      rw [heq, map_mul, h0, ← pow_two, ← Units.val_pow_eq_pow_val, sqrtUnit_sq]
    · refine ⟨(1 : PGL2.B K) ⊗ₜ[K] PGL2.q K (1, 1) (1, 1), fun r => ?_⟩
      change ((T_S2 K).τ (liftTorusAdj K r)).eval
        ((1 : SL2.Coord K) ⊗ₜ[K] (PGL2.incl K (PGL2.q K (1, 1) (1, 1)))) = (r 1 : K)
      have heq : (1 : SL2.Coord K) ⊗ₜ[K] (PGL2.incl K (PGL2.q K (1, 1) (1, 1))) =
          gen K (1, (1, 1)) * gen K (1, (1, 1)) := by
        rw [PGL2.incl_q]
        change (1 : SL2.Coord K) ⊗ₜ[K] (SL2.e K * SL2.e K) =
          ((1 : SL2.Coord K) ⊗ₜ[K] SL2.e K) * ((1 : SL2.Coord K) ⊗ₜ[K] SL2.e K)
        rw [Algebra.TensorProduct.tmul_mul_tmul _ _ _ _, mul_one]
      have h1 : ((T_S2 K).τ (liftTorusAdj K r)).eval (gen K (1, (1, 1))) = (sqrtUnit K (r 1) : Kˣ) :=
        T_S2_eval_gen K (liftTorusAdj K r) (1, (1, 1))
      rw [heq, map_mul, h1, ← pow_two, ← Units.val_pow_eq_pow_val, sqrtUnit_sq]

/-- Explicit matched rank-2 flag for `PGL₂ × PGL₂`. -/
def flagAdj : (Adj K).Flag where
  rank := 2
  T := T_Adj K
  maximal := by
    let := finite_type_S2 K
    intro l S hS
    exact (pointsIsoAdj K).maximal ((S2 K).separating_of_smooth (reductiveS2 K).smooth)
      (T := T_S2 K) (R := T_Adj K) (T_S2_maximal K) (torusHomAdj_range K) S hS
  plus := (pointsIsoAdj K).sub (plus_S2 K)
  minus := (pointsIsoAdj K).sub (minus_S2 K)
  positive := (pointsIsoAdj K).borel (plus_S2_borel K)
  negative := (pointsIsoAdj K).borel (minus_S2_borel K)
  opposite := by
    ext x
    obtain ⟨y, rfl⟩ := (pointsIsoAdj K).e.surjective x
    change ((pointsIsoAdj K).e y ∈ Subgroup.map (pointsIsoAdj K).e.toMonoidHom (plus_S2 K) ∧
        (pointsIsoAdj K).e y ∈ Subgroup.map (pointsIsoAdj K).e.toMonoidHom (minus_S2 K)) ↔
        (pointsIsoAdj K).e y ∈ (torusHomAdj K).range
    rw [torusHomAdj_range]
    change ((pointsIsoAdj K).e y ∈ Subgroup.map (pointsIsoAdj K).e.toMonoidHom (plus_S2 K) ∧
        (pointsIsoAdj K).e y ∈ Subgroup.map (pointsIsoAdj K).e.toMonoidHom (minus_S2 K)) ↔
        (pointsIsoAdj K).e y ∈ Subgroup.map (pointsIsoAdj K).e.toMonoidHom (T_S2 K).τ.range
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, Subgroup.mem_map_equiv,
      MulEquiv.symm_apply_apply]
    exact Set.ext_iff.mp (congrArg SetLike.coe (flagS2 K).opposite) y

end FlagAdj

end
end CharTwo.Coupled
