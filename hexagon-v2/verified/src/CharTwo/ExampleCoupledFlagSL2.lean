import CharTwo.ExampleCoupledSL2Borel
import CharTwo.ExampleCoupledSL2Cohomology
import CharTwo.SymbolPGLStandard
import CharTwo.SymbolPGLWeightTransfer
import CharTwo.RootData
import CharTwo.DerivedCharacter

/-!
# Explicit rank-2 flag, root data, and untwisted weights for SL₂ × SL₂

Over an algebraically closed field of characteristic two, we construct the
standard diagonal torus `T_S2`, opposite Borel subgroups `B⁻ × B⁻` and
`B⁺ × B⁺`, explicit root data `dataS2` with positive roots `![2, 0]` and
`![0, 2]`, and verify that `u₁ * u₂` has untwisted weight `![1, 1]`.
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup CharTwo.Lattice Polynomial

variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

/-- Negation automorphism `-id` on `Lattice r`. -/
def negEquiv (r : ℕ) : Lattice r ≃ₗ[ℤ] Lattice r where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  map_smul' c x := by simp

private def torusHomS2 : TorusPoints K 2 →* (S2 K).Point K where
  toFun t := (pointsS2 K K).symm (diagInv (t 0), diagInv (t 1))
  map_one' := by
    change (pointsS2 K K).symm (diagInv 1, diagInv 1) = 1
    rw [diagInv_one]; exact map_one _
  map_mul' s t := by
    change (pointsS2 K K).symm (diagInv (s 0 * t 0), diagInv (s 1 * t 1)) = _
    rw [diagInv_mul, diagInv_mul, ← map_mul]; rfl

omit [CharP K 2] [IsAlgClosed K] in
theorem torusHomS2_points (t : TorusPoints K 2) :
    pointsS2 K K (torusHomS2 K t) = (diagInv (t 0), diagInv (t 1)) :=
  (pointsS2 K K).apply_symm_apply _

omit [CharP K 2] [IsAlgClosed K] in
theorem torusHomS2_eval_gen (t : TorusPoints K 2) (g : GenIdx) :
    (torusHomS2 K t).eval (gen K g) =
      match g with
      | (0, (0, 0)) => ((t 0)⁻¹ : Kˣ)
      | (0, (1, 1)) => (t 0 : Kˣ)
      | (1, (0, 0)) => ((t 1)⁻¹ : Kˣ)
      | (1, (1, 1)) => (t 1 : Kˣ)
      | _ => 0 := by
  rcases g with ⟨k, ⟨i, j⟩⟩
  fin_cases k
  · have h := (pointsS2_fst K (torusHomS2 K t) i j).symm
    rw [torusHomS2_points] at h
    change (torusHomS2 K t).eval (x1 K (i, j)) = _
    rw [h]
    fin_cases i <;> fin_cases j <;> rfl
  · have h := (pointsS2_snd K (torusHomS2 K t) i j).symm
    rw [torusHomS2_points] at h
    change (torusHomS2 K t).eval (x2 K (i, j)) = _
    rw [h]
    fin_cases i <;> fin_cases j <;> rfl

omit [CharP K 2] [IsAlgClosed K] in
theorem mem_torusHomS2_range_iff (x : (S2 K).Point K) :
    x ∈ (torusHomS2 K).range ↔
      x.eval (b1 K) = 0 ∧ x.eval (c1 K) = 0 ∧ x.eval (b2 K) = 0 ∧ x.eval (c2 K) = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨torusHomS2_eval_gen K t (0, (0, 1)), torusHomS2_eval_gen K t (0, (1, 0)),
      torusHomS2_eval_gen K t (1, (0, 1)), torusHomS2_eval_gen K t (1, (1, 0))⟩
  · rintro ⟨hb1, hc1, hb2, hc2⟩
    have h1 := pointsS2_fst K x
    have h2 := pointsS2_snd K x
    have hd1 : (pointsS2 K K x).1 0 0 * (pointsS2 K K x).1 1 1 = 1 := by
      have hd := SL2.determinant (pointsS2 K K x).1
      rw [h1 0 1, hb1, zero_mul, sub_zero] at hd; exact hd
    have hd2 : (pointsS2 K K x).2 0 0 * (pointsS2 K K x).2 1 1 = 1 := by
      have hd := SL2.determinant (pointsS2 K K x).2
      rw [h2 0 1, hb2, zero_mul, sub_zero] at hd; exact hd
    let t0 : Kˣ := Units.mk0 _ (right_ne_zero_of_mul_eq_one hd1)
    let t1 : Kˣ := Units.mk0 _ (right_ne_zero_of_mul_eq_one hd2)
    refine ⟨![t0, t1], (pointsS2 K K).injective ?_⟩
    rw [torusHomS2_points]
    apply Prod.ext <;> (ext i j; fin_cases i <;> fin_cases j)
    · apply mul_right_cancel₀ t0.ne_zero
      change ((t0⁻¹ : Kˣ) : K) * (t0 : K) = (pointsS2 K K x).1 0 0 * (pointsS2 K K x).1 1 1
      rw [Units.inv_mul]; exact hd1.symm
    · exact ((h1 0 1).trans hb1).symm
    · exact ((h1 1 0).trans hc1).symm
    · rfl
    · apply mul_right_cancel₀ t1.ne_zero
      change ((t1⁻¹ : Kˣ) : K) * (t1 : K) = (pointsS2 K K x).2 0 0 * (pointsS2 K K x).2 1 1
      rw [Units.inv_mul]; exact hd2.symm
    · exact ((h2 0 1).trans hb2).symm
    · exact ((h2 1 0).trans hc2).symm
    · rfl

omit [CharP K 2] [IsAlgClosed K] in
private theorem closed_of_zero {a : A2 K} {Z : Set ((S2 K).Point K)}
    (hZ : ∀ x ∈ Z, x.eval a = 0) {x : (S2 K).Point K} (hx : x.eval a ≠ 0) :
    ∃ f : (S2 K).Point K → K, (S2 K).Regular f ∧ f x ≠ 0 ∧ ∀ y ∈ Z, f y = 0 :=
  ⟨fun y => y.eval a, ⟨1, fun _ => a, fun _ => 1, fun _ => by simp⟩, hx, hZ⟩

omit [CharP K 2] [IsAlgClosed K] in
private theorem character_two (a : Lattice 2) (t : TorusPoints K 2) :
    (character a t : K) = ((t 0) ^ (a 0) : Kˣ) * ((t 1) ^ (a 1) : Kˣ) := by
  rw [character, Fin.prod_univ_two, Units.val_mul]

/-- The standard rank-2 maximal torus of `SL₂ × SL₂`. -/
def T_S2 : (S2 K).Torus 2 where
  τ := torusHomS2 K
  closed := by
    intro x hx
    rw [SetLike.mem_coe, mem_torusHomS2_range_iff] at hx
    by_cases hb1 : x.eval (b1 K) ≠ 0
    · exact closed_of_zero K (fun y hy => ((mem_torusHomS2_range_iff K y).mp hy).1) hb1
    by_cases hc1 : x.eval (c1 K) ≠ 0
    · exact closed_of_zero K (fun y hy => ((mem_torusHomS2_range_iff K y).mp hy).2.1) hc1
    by_cases hb2 : x.eval (b2 K) ≠ 0
    · exact closed_of_zero K (fun y hy => ((mem_torusHomS2_range_iff K y).mp hy).2.2.1) hb2
    by_cases hc2 : x.eval (c2 K) ≠ 0
    · exact closed_of_zero K (fun y hy => ((mem_torusHomS2_range_iff K y).mp hy).2.2.2) hc2
    push Not at hb1 hc1 hb2 hc2
    exact absurd ⟨hb1, hc1, hb2, hc2⟩ hx
  regular a := by
    induction a using gen_induction K with
    | scalar r =>
      refine ⟨{0}, fun _ => r, fun t => ?_⟩
      rw [Finset.sum_singleton, character_zero, Units.val_one, mul_one]
      exact (torusHomS2 K t).eval.commutes r
    | add u v hu hv =>
      obtain ⟨S₁, c₁, h₁⟩ := hu
      obtain ⟨S₂, c₂, h₂⟩ := hv
      classical
      refine ⟨S₁ ∪ S₂, fun i => (if i ∈ S₁ then c₁ i else 0) + (if i ∈ S₂ then c₂ i else 0),
        fun t => ?_⟩
      rw [map_add, h₁, h₂]
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      congr 1
      · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]
      · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]
    | mul u g hu =>
      obtain ⟨S, c, h⟩ := hu
      have hshift (d : Lattice 2)
          (hd : ∀ t, (torusHomS2 K t).eval (gen K g) = (character d t : K)) :
          ∃ (S' : Finset (Lattice 2)) (c' : Lattice 2 → K),
            ∀ t, (torusHomS2 K t).eval (u * gen K g) = ∑ i ∈ S', c' i * (character i t : K) := by
        classical
        refine ⟨S.image (· + d), fun j => c (j - d), fun t => ?_⟩
        rw [map_mul, h, hd, Finset.sum_mul,
          Finset.sum_image (fun x _ y _ hxy => add_right_cancel hxy)]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [add_sub_cancel_right, character_add, Units.val_mul, mul_assoc]
      rcases g with ⟨k, ⟨i, j⟩⟩
      fin_cases k <;> fin_cases i <;> fin_cases j
      · exact hshift ![-1, 0] fun t => by
          rw [torusHomS2_eval_gen, character_two]; simp
      · refine ⟨∅, 0, fun t => ?_⟩
        change (torusHomS2 K t).eval (u * gen K (0, (0, 1))) = 0
        rw [map_mul, show (torusHomS2 K t).eval (gen K (0, (0, 1))) = 0 from
          torusHomS2_eval_gen K t (0, (0, 1)), mul_zero]
      · refine ⟨∅, 0, fun t => ?_⟩
        change (torusHomS2 K t).eval (u * gen K (0, (1, 0))) = 0
        rw [map_mul, show (torusHomS2 K t).eval (gen K (0, (1, 0))) = 0 from
          torusHomS2_eval_gen K t (0, (1, 0)), mul_zero]
      · exact hshift ![1, 0] fun t => by
          rw [torusHomS2_eval_gen, character_two]; simp
      · exact hshift ![0, -1] fun t => by
          rw [torusHomS2_eval_gen, character_two]; simp
      · refine ⟨∅, 0, fun t => ?_⟩
        change (torusHomS2 K t).eval (u * gen K (1, (0, 1))) = 0
        rw [map_mul, show (torusHomS2 K t).eval (gen K (1, (0, 1))) = 0 from
          torusHomS2_eval_gen K t (1, (0, 1)), mul_zero]
      · refine ⟨∅, 0, fun t => ?_⟩
        change (torusHomS2 K t).eval (u * gen K (1, (1, 0))) = 0
        rw [map_mul, show (torusHomS2 K t).eval (gen K (1, (1, 0))) = 0 from
          torusHomS2_eval_gen K t (1, (1, 0)), mul_zero]
      · exact hshift ![0, 1] fun t => by
          rw [torusHomS2_eval_gen, character_two]; simp
  coordinates i := by
    fin_cases i
    · exact ⟨e1 K, fun t => torusHomS2_eval_gen K t (0, (1, 1))⟩
    · exact ⟨e2 K, fun t => torusHomS2_eval_gen K t (1, (1, 1))⟩

omit [CharP K 2] [IsAlgClosed K] in
theorem T_S2_points (t : TorusPoints K 2) :
    pointsS2 K K ((T_S2 K).τ t) = (diagInv (t 0), diagInv (t 1)) :=
  torusHomS2_points K t

theorem T_S2_maximal : (T_S2 K).Maximal := by
  intro l S hle
  apply le_antisymm _ hle
  obtain ⟨t₀, ht₀⟩ := exists_unit_sq_ne_one (K := K)
  have hdiff : (t₀ : K) + ((t₀⁻¹ : Kˣ) : K) ≠ 0 := by
    intro h
    apply ht₀
    have h1 := congrArg ((t₀ : K) * ·) h
    rw [mul_zero, mul_add, ← pow_two, Units.mul_inv] at h1
    exact h1
  let d : (S2 K).Point K := (T_S2 K).τ ![t₀, t₀]
  have hdS : d ∈ S.τ.range := hle ⟨![t₀, t₀], rfl⟩
  intro x hx
  have hcomm : d * x = x * d := by
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, hv⟩ := hdS
    rw [← hv, ← map_mul, ← map_mul, mul_comm]
  have hmat := congrArg (pointsS2 K K) hcomm
  dsimp only [d] at hmat
  rw [map_mul, map_mul, T_S2_points] at hmat
  have h1 := congrArg Prod.fst hmat
  have h2 := congrArg Prod.snd hmat
  have off_zero (m : SL2.Mat K) (hm : diagInv t₀ * m = m * diagInv t₀) :
      m 0 1 = 0 ∧ m 1 0 = 0 := by
    have hd00 : diagInv t₀ 0 0 = ((t₀⁻¹ : Kˣ) : K) := rfl
    have hd01 : diagInv t₀ 0 1 = 0 := rfl
    have hd10 : diagInv t₀ 1 0 = 0 := rfl
    have hd11 : diagInv t₀ 1 1 = (t₀ : K) := rfl
    constructor
    · have e := congrArg (fun g : SL2.Mat K => g 0 1) hm
      rw [SL2.mul_apply, SL2.mul_apply, hd00, hd01, hd11, zero_mul, add_zero, mul_zero,
        zero_add] at e
      have h0 : ((t₀ : K) + ((t₀⁻¹ : Kˣ) : K)) * m 0 1 = 0 := by
        calc
          ((t₀ : K) + ((t₀⁻¹ : Kˣ) : K)) * m 0 1 = m 0 1 * (t₀ : K) + ((t₀⁻¹ : Kˣ) : K) * m 0 1 := by ring
          _ = ((t₀⁻¹ : Kˣ) : K) * m 0 1 + ((t₀⁻¹ : Kˣ) : K) * m 0 1 := by rw [← e]
          _ = 0 := CharTwo.add_self_eq_zero _
      exact (mul_eq_zero.mp h0).resolve_left hdiff
    · have e := congrArg (fun g : SL2.Mat K => g 1 0) hm
      rw [SL2.mul_apply, SL2.mul_apply, hd00, hd10, hd11, zero_mul, zero_add, mul_zero,
        add_zero] at e
      have h0 : ((t₀ : K) + ((t₀⁻¹ : Kˣ) : K)) * m 1 0 = 0 := by
        calc
          ((t₀ : K) + ((t₀⁻¹ : Kˣ) : K)) * m 1 0 = (t₀ : K) * m 1 0 + m 1 0 * ((t₀⁻¹ : Kˣ) : K) := by ring
          _ = m 1 0 * ((t₀⁻¹ : Kˣ) : K) + m 1 0 * ((t₀⁻¹ : Kˣ) : K) := by rw [e]
          _ = 0 := CharTwo.add_self_eq_zero _
      exact (mul_eq_zero.mp h0).resolve_left hdiff
  obtain ⟨hb1, hc1⟩ := off_zero _ h1
  obtain ⟨hb2, hc2⟩ := off_zero _ h2
  rw [T_S2, mem_torusHomS2_range_iff]
  exact ⟨(pointsS2_fst K x 0 1).symm.trans hb1, (pointsS2_fst K x 1 0).symm.trans hc1,
    (pointsS2_snd K x 0 1).symm.trans hb2, (pointsS2_snd K x 1 0).symm.trans hc2⟩

def plus_S2 : Subgroup ((S2 K).Point K) :=
  ((lowerSub K).prod (lowerSub K)).map (pointsS2 K K).symm.toMonoidHom

def minus_S2 : Subgroup ((S2 K).Point K) :=
  ((upperSub K).prod (upperSub K)).map (pointsS2 K K).symm.toMonoidHom

omit [CharP K 2] [IsAlgClosed K] in
theorem mem_plus_S2_iff (x : (S2 K).Point K) :
    x ∈ plus_S2 K ↔ x.eval (b1 K) = 0 ∧ x.eval (b2 K) = 0 := by
  constructor
  · rintro ⟨⟨g₁, g₂⟩, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← pointsS2_fst]; change (pointsS2 K K ((pointsS2 K K).symm (g₁, g₂))).1 0 1 = 0
      rw [MulEquiv.apply_symm_apply]; exact h1
    · rw [← pointsS2_snd]; change (pointsS2 K K ((pointsS2 K K).symm (g₁, g₂))).2 0 1 = 0
      rw [MulEquiv.apply_symm_apply]; exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨pointsS2 K K x, ⟨?_, ?_⟩, (pointsS2 K K).symm_apply_apply x⟩
    · change (pointsS2 K K x).1 0 1 = 0; rw [pointsS2_fst]; exact h1
    · change (pointsS2 K K x).2 0 1 = 0; rw [pointsS2_snd]; exact h2

omit [CharP K 2] [IsAlgClosed K] in
theorem mem_minus_S2_iff (x : (S2 K).Point K) :
    x ∈ minus_S2 K ↔ x.eval (c1 K) = 0 ∧ x.eval (c2 K) = 0 := by
  constructor
  · rintro ⟨⟨g₁, g₂⟩, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← pointsS2_fst]; change (pointsS2 K K ((pointsS2 K K).symm (g₁, g₂))).1 1 0 = 0
      rw [MulEquiv.apply_symm_apply]; exact h1
    · rw [← pointsS2_snd]; change (pointsS2 K K ((pointsS2 K K).symm (g₁, g₂))).2 1 0 = 0
      rw [MulEquiv.apply_symm_apply]; exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨pointsS2 K K x, ⟨?_, ?_⟩, (pointsS2 K K).symm_apply_apply x⟩
    · change (pointsS2 K K x).1 1 0 = 0; rw [pointsS2_fst]; exact h1
    · change (pointsS2 K K x).2 1 0 = 0; rw [pointsS2_snd]; exact h2

theorem plus_S2_borel : (S2 K).Borel (plus_S2 K) := by
  have hcl : (S2 K).Closed (plus_S2 K : Set ((S2 K).Point K)) := by
    intro x hx
    rw [SetLike.mem_coe, mem_plus_S2_iff] at hx
    by_cases hb1 : x.eval (b1 K) ≠ 0
    · exact closed_of_zero K (fun y hy => ((mem_plus_S2_iff K y).mp hy).1) hb1
    by_cases hb2 : x.eval (b2 K) ≠ 0
    · exact closed_of_zero K (fun y hy => ((mem_plus_S2_iff K y).mp hy).2) hb2
    push Not at hb1 hb2
    exact absurd ⟨hb1, hb2⟩ hx
  have hconn : (S2 K).Connected (plus_S2 K : Set ((S2 K).Point K)) := by
    have hset : (plus_S2 K : Set ((S2 K).Point K)) =
        (prodPoints (SL2.group K) (SL2.group K) K).symm ''
          (((lowerSub K).map (SL2.points K K).symm.toMonoidHom : Subgroup _) ×ˢ
           ((lowerSub K).map (SL2.points K K).symm.toMonoidHom : Subgroup _)) := by
      ext x
      constructor
      · rintro ⟨⟨g₁, g₂⟩, ⟨h1, h2⟩, rfl⟩
        exact ⟨((SL2.points K K).symm g₁, (SL2.points K K).symm g₂),
          ⟨⟨g₁, h1, rfl⟩, ⟨g₂, h2, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨_, _⟩, ⟨⟨g₁, h1, rfl⟩, ⟨g₂, h2, rfl⟩⟩, rfl⟩
        exact ⟨(g₁, g₂), ⟨h1, h2⟩, rfl⟩
    rw [hset]
    exact prod_connected K (lowerSub_connected K) (lowerSub_connected K)
  have hsol : Group.IsSolvable (plus_S2 K) := by
    let e : (lowerSub K × lowerSub K) ≃* plus_S2 K :=
      ((Subgroup.prodEquiv (lowerSub K) (lowerSub K)).symm.trans
        ((pointsS2 K K).symm.subgroupMap ((lowerSub K).prod (lowerSub K))))
    let := lowerSub_solvable K
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  refine ⟨⟨hcl, hconn, hsol⟩, fun C hC hle => ?_⟩
  let := hC.2.2
  let C' := C.map (pointsS2 K K).toMonoidHom
  let f1 : C →* C'.map (MonoidHom.fst _ _) :=
    { toFun := fun x => ⟨(pointsS2 K K x.val).1, ⟨pointsS2 K K x.val, ⟨x.val, x.prop, rfl⟩, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  have hC'1 : Group.IsSolvable (C'.map (MonoidHom.fst _ _)) :=
    Group.isSolvable_of_surjective (f := f1) (by
      rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  have h1 : C'.map (MonoidHom.fst _ _) = lowerSub K := by
    apply lowerSub_max_solvable
    intro g hg
    refine ⟨(g, 1), ⟨(pointsS2 K K).symm (g, 1), hle ⟨(g, 1), ⟨hg, Subgroup.one_mem _⟩, rfl⟩,
      (pointsS2 K K).apply_symm_apply _⟩, rfl⟩
  let f2 : C →* C'.map (MonoidHom.snd _ _) :=
    { toFun := fun x => ⟨(pointsS2 K K x.val).2, ⟨pointsS2 K K x.val, ⟨x.val, x.prop, rfl⟩, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  have hC'2 : Group.IsSolvable (C'.map (MonoidHom.snd _ _)) :=
    Group.isSolvable_of_surjective (f := f2) (by
      rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  have h2 : C'.map (MonoidHom.snd _ _) = lowerSub K := by
    apply lowerSub_max_solvable
    intro g hg
    refine ⟨(1, g), ⟨(pointsS2 K K).symm (1, g), hle ⟨(1, g), ⟨Subgroup.one_mem _, hg⟩, rfl⟩,
      (pointsS2 K K).apply_symm_apply _⟩, rfl⟩
  apply le_antisymm _ hle
  intro x hx
  have hf : (pointsS2 K K x).1 ∈ lowerSub K := by
    rw [← h1]; exact ⟨pointsS2 K K x, ⟨x, hx, rfl⟩, rfl⟩
  have hs : (pointsS2 K K x).2 ∈ lowerSub K := by
    rw [← h2]; exact ⟨pointsS2 K K x, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨pointsS2 K K x, ⟨hf, hs⟩, (pointsS2 K K).symm_apply_apply x⟩

theorem minus_S2_borel : (S2 K).Borel (minus_S2 K) := by
  have hcl : (S2 K).Closed (minus_S2 K : Set ((S2 K).Point K)) := by
    intro x hx
    rw [SetLike.mem_coe, mem_minus_S2_iff] at hx
    by_cases hc1 : x.eval (c1 K) ≠ 0
    · exact closed_of_zero K (fun y hy => ((mem_minus_S2_iff K y).mp hy).1) hc1
    by_cases hc2 : x.eval (c2 K) ≠ 0
    · exact closed_of_zero K (fun y hy => ((mem_minus_S2_iff K y).mp hy).2) hc2
    push Not at hc1 hc2
    exact absurd ⟨hc1, hc2⟩ hx
  have hconn : (S2 K).Connected (minus_S2 K : Set ((S2 K).Point K)) := by
    have hset : (minus_S2 K : Set ((S2 K).Point K)) =
        (prodPoints (SL2.group K) (SL2.group K) K).symm ''
          (((upperSub K).map (SL2.points K K).symm.toMonoidHom : Subgroup _) ×ˢ
           ((upperSub K).map (SL2.points K K).symm.toMonoidHom : Subgroup _)) := by
      ext x
      constructor
      · rintro ⟨⟨g₁, g₂⟩, ⟨h1, h2⟩, rfl⟩
        exact ⟨((SL2.points K K).symm g₁, (SL2.points K K).symm g₂),
          ⟨⟨g₁, h1, rfl⟩, ⟨g₂, h2, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨_, _⟩, ⟨⟨g₁, h1, rfl⟩, ⟨g₂, h2, rfl⟩⟩, rfl⟩
        exact ⟨(g₁, g₂), ⟨h1, h2⟩, rfl⟩
    rw [hset]
    exact prod_connected K (upperSub_connected K) (upperSub_connected K)
  have hsol : Group.IsSolvable (minus_S2 K) := by
    let e : (upperSub K × upperSub K) ≃* minus_S2 K :=
      ((Subgroup.prodEquiv (upperSub K) (upperSub K)).symm.trans
        ((pointsS2 K K).symm.subgroupMap ((upperSub K).prod (upperSub K))))
    let := upperSub_solvable K
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  refine ⟨⟨hcl, hconn, hsol⟩, fun C hC hle => ?_⟩
  let := hC.2.2
  let C' := C.map (pointsS2 K K).toMonoidHom
  let f1 : C →* C'.map (MonoidHom.fst _ _) :=
    { toFun := fun x => ⟨(pointsS2 K K x.val).1, ⟨pointsS2 K K x.val, ⟨x.val, x.prop, rfl⟩, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  have hC'1 : Group.IsSolvable (C'.map (MonoidHom.fst _ _)) :=
    Group.isSolvable_of_surjective (f := f1) (by
      rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  have h1 : C'.map (MonoidHom.fst _ _) = upperSub K := by
    apply upperSub_max_solvable
    intro g hg
    refine ⟨(g, 1), ⟨(pointsS2 K K).symm (g, 1), hle ⟨(g, 1), ⟨hg, Subgroup.one_mem _⟩, rfl⟩,
      (pointsS2 K K).apply_symm_apply _⟩, rfl⟩
  let f2 : C →* C'.map (MonoidHom.snd _ _) :=
    { toFun := fun x => ⟨(pointsS2 K K x.val).2, ⟨pointsS2 K K x.val, ⟨x.val, x.prop, rfl⟩, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  have hC'2 : Group.IsSolvable (C'.map (MonoidHom.snd _ _)) :=
    Group.isSolvable_of_surjective (f := f2) (by
      rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  have h2 : C'.map (MonoidHom.snd _ _) = upperSub K := by
    apply upperSub_max_solvable
    intro g hg
    refine ⟨(1, g), ⟨(pointsS2 K K).symm (1, g), hle ⟨(1, g), ⟨Subgroup.one_mem _, hg⟩, rfl⟩,
      (pointsS2 K K).apply_symm_apply _⟩, rfl⟩
  apply le_antisymm _ hle
  intro x hx
  have hf : (pointsS2 K K x).1 ∈ upperSub K := by
    rw [← h1]; exact ⟨pointsS2 K K x, ⟨x, hx, rfl⟩, rfl⟩
  have hs : (pointsS2 K K x).2 ∈ upperSub K := by
    rw [← h2]; exact ⟨pointsS2 K K x, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨pointsS2 K K x, ⟨hf, hs⟩, (pointsS2 K K).symm_apply_apply x⟩

/-- Explicit rank-2 flag for `SL₂ × SL₂`. -/
def flagS2 : (S2 K).Flag where
  rank := 2
  T := T_S2 K
  maximal := T_S2_maximal K
  plus := plus_S2 K
  minus := minus_S2 K
  positive := plus_S2_borel K
  negative := minus_S2_borel K
  opposite := by
    ext x
    change (x ∈ plus_S2 K ∧ x ∈ minus_S2 K) ↔ x ∈ (torusHomS2 K).range
    rw [mem_plus_S2_iff, mem_minus_S2_iff, mem_torusHomS2_range_iff]
    tauto

private def evLower1 : A2 K →ₐ[K] K[X] := evaluateS2 K (SL2.lower X) 1
private def evLower2 : A2 K →ₐ[K] K[X] := evaluateS2 K 1 (SL2.lower X)

omit [CharP K 2] [IsAlgClosed K] in
private theorem evLower1_eval (a : A2 K) (c : K) :
    (evLower1 K a).eval c = ((pointsS2 K K).symm (SL2.lower c, 1)).eval a := by
  have h : (aeval c).comp (evLower1 K) = ((pointsS2 K K).symm (SL2.lower c, 1)).eval := by
    apply hom_ext_S2 <;> rintro ⟨i, j⟩
    · rw [AlgHom.comp_apply, evLower1, evalS2_x1, ← pointsS2_fst, MulEquiv.apply_symm_apply]
      fin_cases i <;> fin_cases j <;> simp [SL2.lower, SL2.matrix]
    · rw [AlgHom.comp_apply, evLower1, evalS2_x2, ← pointsS2_snd, MulEquiv.apply_symm_apply]
      fin_cases i <;> fin_cases j <;> simp
  exact DFunLike.congr_fun h a

omit [CharP K 2] [IsAlgClosed K] in
private theorem evLower2_eval (a : A2 K) (c : K) :
    (evLower2 K a).eval c = ((pointsS2 K K).symm (1, SL2.lower c)).eval a := by
  have h : (aeval c).comp (evLower2 K) = ((pointsS2 K K).symm (1, SL2.lower c)).eval := by
    apply hom_ext_S2 <;> rintro ⟨i, j⟩
    · rw [AlgHom.comp_apply, evLower2, evalS2_x1, ← pointsS2_fst, MulEquiv.apply_symm_apply]
      fin_cases i <;> fin_cases j <;> simp
    · rw [AlgHom.comp_apply, evLower2, evalS2_x2, ← pointsS2_snd, MulEquiv.apply_symm_apply]
      fin_cases i <;> fin_cases j <;> simp [SL2.lower, SL2.matrix]
  exact DFunLike.congr_fun h a

omit [CharP K 2] [IsAlgClosed K] in
private theorem evLower1_coeff0 (a : A2 K) : (evLower1 K a).coeff 0 = (S2 K).ε a := by
  rw [Polynomial.coeff_zero_eq_eval_zero, evLower1_eval]
  have h1 : (SL2.lower (0 : K), (1 : SL2.Mat K)) = 1 :=
    Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [SL2.lower, SL2.matrix]) rfl
  change ((pointsS2 K K).symm (SL2.lower (0 : K), (1 : SL2.Mat K))).eval a = _
  rw [h1, map_one]; rfl

omit [CharP K 2] [IsAlgClosed K] in
private theorem evLower2_coeff0 (a : A2 K) : (evLower2 K a).coeff 0 = (S2 K).ε a := by
  rw [Polynomial.coeff_zero_eq_eval_zero, evLower2_eval]
  have h1 : ((1 : SL2.Mat K), SL2.lower (0 : K)) = 1 :=
    Prod.ext rfl (by ext i j; fin_cases i <;> fin_cases j <;> simp [SL2.lower, SL2.matrix])
  change ((pointsS2 K K).symm ((1 : SL2.Mat K), SL2.lower (0 : K))).eval a = _
  rw [h1, map_one]; rfl

def rootVec1 : (S2 K).lie :=
  ⟨Dual.ofLin (S2 K)
    { toFun := fun a => (evLower1 K a).coeff 1
      map_add' := fun a b => by rw [map_add, coeff_add]
      map_smul' := fun r a => by
        rw [map_smul, smul_eq_C_mul, coeff_C_mul, smul_eq_mul, RingHom.id_apply] },
   (mem_lie _).mpr fun a b => by
    change (evLower1 K (a * b)).coeff 1 =
      (S2 K).ε a * (evLower1 K b).coeff 1 + (S2 K).ε b * (evLower1 K a).coeff 1
    rw [map_mul, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      show Finset.antidiagonal 0 = {(0, 0)} from rfl, Finset.sum_singleton,
      evLower1_coeff0, evLower1_coeff0]
    ring⟩

def rootVec2 : (S2 K).lie :=
  ⟨Dual.ofLin (S2 K)
    { toFun := fun a => (evLower2 K a).coeff 1
      map_add' := fun a b => by rw [map_add, coeff_add]
      map_smul' := fun r a => by
        rw [map_smul, smul_eq_C_mul, coeff_C_mul, smul_eq_mul, RingHom.id_apply] },
   (mem_lie _).mpr fun a b => by
    change (evLower2 K (a * b)).coeff 1 =
      (S2 K).ε a * (evLower2 K b).coeff 1 + (S2 K).ε b * (evLower2 K a).coeff 1
    rw [map_mul, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      show Finset.antidiagonal 0 = {(0, 0)} from rfl, Finset.sum_singleton,
      evLower2_coeff0, evLower2_coeff0]
    ring⟩

omit [CharP K 2] [IsAlgClosed K] in
theorem rootVec1_c1 : (rootVec1 K).val.lin (c1 K) = 1 := by
  change (evLower1 K (x1 K (1, 0))).coeff 1 = 1
  rw [evLower1, evalS2_x1]
  exact coeff_X_one

omit [CharP K 2] [IsAlgClosed K] in
theorem rootVec2_c2 : (rootVec2 K).val.lin (c2 K) = 1 := by
  change (evLower2 K (x2 K (1, 0))).coeff 1 = 1
  rw [evLower2, evalS2_x2]
  exact coeff_X_one

omit [CharP K 2] in
theorem rootVec1_in_plus : rootVec1 K ∈ subgroupLie (plus_S2 K) := by
  intro a ha
  change (evLower1 K a).coeff 1 = 0
  have hp : evLower1 K a = 0 := by
    apply Polynomial.funext
    intro c
    rw [eval_zero, evLower1_eval]
    exact ha _ ⟨(SL2.lower c, 1), ⟨rfl, rfl⟩, rfl⟩
  rw [hp, coeff_zero]

omit [CharP K 2] in
theorem rootVec2_in_plus : rootVec2 K ∈ subgroupLie (plus_S2 K) := by
  intro a ha
  change (evLower2 K a).coeff 1 = 0
  have hp : evLower2 K a = 0 := by
    apply Polynomial.funext
    intro c
    rw [eval_zero, evLower2_eval]
    exact ha _ ⟨(1, SL2.lower c), ⟨rfl, rfl⟩, rfl⟩
  rw [hp, coeff_zero]

theorem rootVec1_weight (t : TorusPoints K 2) :
    (conjugate ((T_S2 K).τ t)⁻¹).tangent (rootVec1 K) =
      (character ![2, 0] t : K) • rootVec1 K := by
  apply Subtype.ext; apply Dual.ext; intro a
  rw [Hom.tangent_apply]
  change (evLower1 K ((conjugate ((T_S2 K).τ t)⁻¹).pull a)).coeff 1 =
    (character ![2, 0] t : K) * (evLower1 K a).coeff 1
  have hpoly : evLower1 K ((conjugate ((T_S2 K).τ t)⁻¹).pull a) =
      (evLower1 K a).comp (C ((t 0 : K) ^ 2) * X) := by
    apply Polynomial.funext
    intro c
    rw [evLower1_eval, ← Hom.point_eval, conjugate_at, inv_inv, eval_comp, eval_mul, eval_C,
      eval_X, evLower1_eval]
    congr 1; apply congrArg Point.eval
    apply (pointsS2 K K).injective
    rw [map_mul, map_mul, map_inv, T_S2_points, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
    change (diagInv (t 0) * SL2.lower c * (diagInv (t 0))⁻¹,
      diagInv (t 1) * 1 * (diagInv (t 1))⁻¹) = (SL2.lower ((t 0 : K) ^ 2 * c), 1)
    apply Prod.ext
    · ext i j
      rw [diagInv_inv, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
      fin_cases i <;> fin_cases j <;> simp [diagInv, SL2.lower, SL2.matrix]
      ring
    · rw [mul_one, mul_inv_cancel]
  rw [hpoly]
  have hchar : (character ![2, 0] t : K) = (t 0 : K) ^ 2 := by
    rw [character_two]; simp
  rw [hchar]
  have hc1 (p : K[X]) (r : K) : (p.comp (C r * X)).coeff 1 = r * p.coeff 1 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
    | monomial n c =>
      rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
      by_cases h : n = 1
      · subst h; simp [mul_comm]
      · simp [Ne.symm h]
  exact hc1 _ _

theorem rootVec2_weight (t : TorusPoints K 2) :
    (conjugate ((T_S2 K).τ t)⁻¹).tangent (rootVec2 K) =
      (character ![0, 2] t : K) • rootVec2 K := by
  apply Subtype.ext; apply Dual.ext; intro a
  rw [Hom.tangent_apply]
  change (evLower2 K ((conjugate ((T_S2 K).τ t)⁻¹).pull a)).coeff 1 =
    (character ![0, 2] t : K) * (evLower2 K a).coeff 1
  have hpoly : evLower2 K ((conjugate ((T_S2 K).τ t)⁻¹).pull a) =
      (evLower2 K a).comp (C ((t 1 : K) ^ 2) * X) := by
    apply Polynomial.funext
    intro c
    rw [evLower2_eval, ← Hom.point_eval, conjugate_at, inv_inv, eval_comp, eval_mul, eval_C,
      eval_X, evLower2_eval]
    congr 1; apply congrArg Point.eval
    apply (pointsS2 K K).injective
    rw [map_mul, map_mul, map_inv, T_S2_points, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
    change (diagInv (t 0) * 1 * (diagInv (t 0))⁻¹,
      diagInv (t 1) * SL2.lower c * (diagInv (t 1))⁻¹) = (1, SL2.lower ((t 1 : K) ^ 2 * c))
    apply Prod.ext
    · rw [mul_one, mul_inv_cancel]
    · ext i j
      rw [diagInv_inv, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
      fin_cases i <;> fin_cases j <;> simp [diagInv, SL2.lower, SL2.matrix]
      ring
  rw [hpoly]
  have hchar : (character ![0, 2] t : K) = (t 1 : K) ^ 2 := by
    rw [character_two]; simp
  rw [hchar]
  have hc1 (p : K[X]) (r : K) : (p.comp (C r * X)).coeff 1 = r * p.coeff 1 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
    | monomial n c =>
      rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
      by_cases h : n = 1
      · subst h; simp [mul_comm]
      · simp [Ne.symm h]
  exact hc1 _ _

def rootWeightS2 (g : GenIdx) : Lattice 2 :=
  match g with
  | (0, (0, 1)) => ![-2, 0]
  | (0, (1, 0)) => ![2, 0]
  | (1, (0, 1)) => ![0, -2]
  | (1, (1, 0)) => ![0, 2]
  | _ => 0

theorem conj_T_S2_gen (t : TorusPoints K 2) (g : GenIdx) :
    (conjugate ((T_S2 K).τ t)⁻¹).pull (gen K g) =
      (character (rootWeightS2 g) t : K) • gen K g := by
  let := finite_type_S2 K
  apply (S2 K).separating_of_smooth (reductiveS2 K).smooth
  intro x
  rw [← Hom.point_eval, conjugate_at, inv_inv, map_smul, smul_eq_mul]
  rcases g with ⟨k, ⟨i, j⟩⟩
  fin_cases k
  · change (((T_S2 K).τ t * x * ((T_S2 K).τ t)⁻¹).eval (x1 K (i, j))) = _
    rw [← pointsS2_fst, map_mul, map_mul, map_inv, T_S2_points]
    change (diagInv (t 0) * (pointsS2 K K x).1 * (diagInv (t 0))⁻¹) i j = _
    rw [diagInv_inv, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
    fin_cases i <;> fin_cases j <;>
      (simp [diagInv, SL2.matrix, rootWeightS2, character_two, ← pointsS2_fst];
       field_simp [(t 0).ne_zero])
  · change (((T_S2 K).τ t * x * ((T_S2 K).τ t)⁻¹).eval (x2 K (i, j))) = _
    rw [← pointsS2_snd, map_mul, map_mul, map_inv, T_S2_points]
    change (diagInv (t 1) * (pointsS2 K K x).2 * (diagInv (t 1))⁻¹) i j = _
    rw [diagInv_inv, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
    fin_cases i <;> fin_cases j <;>
      (simp [diagInv, SL2.matrix, rootWeightS2, character_two, ← pointsS2_snd];
       field_simp [(t 1).ne_zero])

private theorem positiveRoot_S2_iff (a : Lattice 2) :
    a ∈ ({![2, 0], ![0, 2]} : Finset (Lattice 2)) ↔ (flagS2 K).PositiveRoot a := by
  constructor
  · intro ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · refine ⟨fun h => by have := congrFun h 0; change (2 : ℤ) = 0 at this; norm_num at this,
        rootVec1 K, rootVec1_in_plus K, fun h => ?_, rootVec1_weight K⟩
      have h1 := congrArg (fun v : (S2 K).lie => v.val.lin (c1 K)) h
      rw [rootVec1_c1] at h1; exact one_ne_zero h1
    · refine ⟨fun h => by have := congrFun h 1; change (2 : ℤ) = 0 at this; norm_num at this,
        rootVec2 K, rootVec2_in_plus K, fun h => ?_, rootVec2_weight K⟩
      have h1 := congrArg (fun v : (S2 K).lie => v.val.lin (c2 K)) h
      rw [rootVec2_c2] at h1; exact one_ne_zero h1
  · rintro ⟨ha0, v, hv_plus, hv0, hv_wt⟩
    have hvan (g : GenIdx) (hne : a ≠ rootWeightS2 g) : v.val.lin (gen K g) = 0 := by
      obtain ⟨t, ht⟩ := Lattice.separate (K := K) hne
      have e := congrArg (fun w : (S2 K).lie => w.val.lin (gen K g)) (hv_wt t)
      change ((conjugate ((T_S2 K).τ t)⁻¹).tangent v).val.lin (gen K g) =
        (character a t : K) * v.val.lin (gen K g) at e
      rw [Hom.tangent_apply, conj_T_S2_gen, map_smul, smul_eq_mul] at e
      have hsub : ((character a t : K) - (character (rootWeightS2 g) t : K)) *
          v.val.lin (gen K g) = 0 := by
        rw [sub_mul, ← e, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h => ht (Units.ext h))
    have hb1 : v.val.lin (b1 K) = 0 := hv_plus (b1 K) fun y hy => ((mem_plus_S2_iff K y).mp hy).1
    have hb2 : v.val.lin (b2 K) = 0 := hv_plus (b2 K) fun y hy => ((mem_plus_S2_iff K y).mp hy).2
    by_cases h1 : a = ![2, 0]
    · rw [h1]; exact Finset.mem_insert_self _ _
    by_cases h2 : a = ![0, 2]
    · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exfalso
    have hall (g : GenIdx) : v.val.lin (gen K g) = 0 := by
      rcases g with ⟨k, ⟨i, j⟩⟩
      fin_cases k <;> fin_cases i <;> fin_cases j
      · exact hvan (0, (0, 0)) ha0
      · exact hb1
      · exact hvan (0, (1, 0)) h1
      · exact hvan (0, (1, 1)) ha0
      · exact hvan (1, (0, 0)) ha0
      · exact hb2
      · exact hvan (1, (1, 0)) h2
      · exact hvan (1, (1, 1)) ha0
    apply hv0
    apply Subtype.ext; apply Dual.ext; intro z
    change v.val.lin z = 0
    induction z using gen_induction K with
    | scalar r =>
      have h0 : Algebra.ofId K (A2 K) r = r • (1 : A2 K) :=
        Algebra.algebraMap_eq_smul_one r
      rw [h0, map_smul]
      have h1 : v.val.lin (1 * 1) = (S2 K).ε 1 * v.val.lin 1 + (S2 K).ε 1 * v.val.lin 1 :=
        (mem_lie _).mp v.prop 1 1
      rw [one_mul, map_one (S2 K).ε, one_mul, CharTwo.add_self_eq_zero] at h1
      rw [h1, smul_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | mul x g hx =>
      rw [(mem_lie _).mp v.prop, hx, hall g, mul_zero, mul_zero, add_zero]

private def corootS2 (a : Lattice 2) : Lattice 2 :=
  if a 0 = 2 then ![1, 0] else ![0, 1]

private theorem cascade_S2 :
    Cascade corootS2 ({![2, 0], ![0, 2]} : Finset (Lattice 2)) {![2, 0], ![0, 2]} := by
  have hfilt1 : ({![2, 0], ![0, 2]} : Finset (Lattice 2)).filter
      (fun b => pair b (corootS2 ![2, 0]) = 0) = {![0, 2]} := by decide
  have hfilt2 : ({![0, 2]} : Finset (Lattice 2)).filter
      (fun b => pair b (corootS2 ![0, 2]) = 0) = ∅ := by decide
  have hhigh1 : Highest ({![2, 0], ![0, 2]} : Finset (Lattice 2)) ![2, 0] := by
    refine ⟨Finset.mem_insert_self _ _, fun b hb hcl => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · rfl
    · exfalso
      have hnonneg : ∀ x ∈ AddSubmonoid.closure
          (({![2, 0], ![0, 2]} : Finset (Lattice 2)) : Set (Lattice 2)), 0 ≤ x 0 := by
        intro x hx
        induction hx using AddSubmonoid.closure_induction with
        | mem y hy =>
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl <;> decide
        | zero => rfl
        | add x y _ _ hx hy => exact add_nonneg hx hy
      have h := hnonneg _ hcl
      have hsub : (![0, 2] - ![2, 0] : Lattice 2) 0 = -2 := by decide
      omega
  have hhigh2 : Highest ({![0, 2]} : Finset (Lattice 2)) ![0, 2] :=
    ⟨Finset.mem_singleton_self _, fun _ hb _ => Finset.mem_singleton.mp hb⟩
  exact Cascade.step hhigh1 (hfilt1 ▸ Cascade.step hhigh2 (hfilt2 ▸ Cascade.empty))

/-- Explicit root data for `flagS2` on `SL₂ × SL₂`. -/
def dataS2 : (flagS2 K).Data where
  roots := {![2, 0], ![0, 2]}
  positive := positiveRoot_S2_iff K
  coroot := corootS2
  reflection := by
    intro (a : Lattice 2) ha
    change a ∈ ({![2, 0], ![0, 2]} : Finset (Lattice 2)) at ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · have hco : corootS2 ![2, 0] = ![1, 0] := by
        change (if (2 : ℤ) = 2 then ![1, 0] else ![0, 1]) = ![1, 0]; rw [ite_eq_left rfl]
      rw [hco]
      refine ⟨(by decide : pair (![2, 0] : Lattice 2) ![1, 0] = 2),
        (pointsS2 K K).symm (weylW K, 1), fun (t : TorusPoints K 2) => ?_⟩
      apply (pointsS2 K K).injective
      change pointsS2 K K (((pointsS2 K K).symm (weylW K, 1))⁻¹ * (T_S2 K).τ t *
        (pointsS2 K K).symm (weylW K, 1)) =
        pointsS2 K K ((T_S2 K).τ (t * (cocharacter ![1, 0] (character ![2, 0] t))⁻¹))
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, T_S2_points, T_S2_points]
      apply Prod.ext
      · change (weylW K)⁻¹ * diagInv (t 0) * weylW K =
          diagInv (t 0 * ((character ![2, 0] t) ^ (1 : ℤ))⁻¹)
        rw [weylW_inv, weylW_conj_diagInv]
        congr 1; apply Units.ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, zpow_one, character_two]
        simp; field_simp
      · change (1 : SL2.Mat K)⁻¹ * diagInv (t 1) * 1 =
          diagInv (t 1 * ((character ![2, 0] t) ^ (0 : ℤ))⁻¹)
        simp
    · have hco : corootS2 ![0, 2] = ![0, 1] := by
        change (if (0 : ℤ) = 2 then ![1, 0] else ![0, 1]) = ![0, 1]
        rw [ite_eq_right (by norm_num : (0 : ℤ) ≠ 2)]
      rw [hco]
      refine ⟨(by decide : pair (![0, 2] : Lattice 2) ![0, 1] = 2),
        (pointsS2 K K).symm (1, weylW K), fun (t : TorusPoints K 2) => ?_⟩
      apply (pointsS2 K K).injective
      change pointsS2 K K (((pointsS2 K K).symm (1, weylW K))⁻¹ * (T_S2 K).τ t *
        (pointsS2 K K).symm (1, weylW K)) =
        pointsS2 K K ((T_S2 K).τ (t * (cocharacter ![0, 1] (character ![0, 2] t))⁻¹))
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, T_S2_points, T_S2_points]
      apply Prod.ext
      · change (1 : SL2.Mat K)⁻¹ * diagInv (t 0) * 1 =
          diagInv (t 0 * ((character ![0, 2] t) ^ (0 : ℤ))⁻¹)
        simp
      · change (weylW K)⁻¹ * diagInv (t 1) * weylW K =
          diagInv (t 1 * ((character ![0, 2] t) ^ (1 : ℤ))⁻¹)
        rw [weylW_inv, weylW_conj_diagInv]
        congr 1; apply Units.ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, zpow_one, character_two]
        simp; field_simp
  w₀ := negEquiv 2
  longest := by
    refine ⟨(pointsS2 K K).symm (weylW K, weylW K), fun g => ?_,
      fun (t : TorusPoints K 2) => ?_⟩
    · change g ∈ plus_S2 K ↔ _ ∈ minus_S2 K
      have hconj : pointsS2 K K (((pointsS2 K K).symm (weylW K, weylW K))⁻¹ * g *
          (pointsS2 K K).symm (weylW K, weylW K)) =
          (weylW K * (pointsS2 K K g).1 * weylW K, weylW K * (pointsS2 K K g).2 * weylW K) := by
        rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
        apply Prod.ext <;> simp [weylW_inv]
      have h1 (m : SL2.Mat K) : weylW K * m * weylW K ∈ upperSub K ↔ m ∈ lowerSub K := by
        rw [← weylW_conj_lowerSub, weylW_conj_inv]
      constructor
      · intro hg
        obtain ⟨⟨m₁, m₂⟩, ⟨hm1, hm2⟩, rfl⟩ := hg
        refine ⟨(weylW K * m₁ * weylW K, weylW K * m₂ * weylW K),
          ⟨(h1 m₁).mpr hm1, (h1 m₂).mpr hm2⟩, (pointsS2 K K).injective ?_⟩
        change pointsS2 K K ((pointsS2 K K).symm _) = pointsS2 K K _
        rw [MulEquiv.apply_symm_apply, hconj]
        change _ = (weylW K * (pointsS2 K K ((pointsS2 K K).symm (m₁, m₂))).1 * weylW K,
          weylW K * (pointsS2 K K ((pointsS2 K K).symm (m₁, m₂))).2 * weylW K)
        rw [MulEquiv.apply_symm_apply]
      · intro hg
        obtain ⟨⟨m₁, m₂⟩, ⟨hm1, hm2⟩, he⟩ := hg
        have he' := congrArg (pointsS2 K K) he
        change pointsS2 K K ((pointsS2 K K).symm (m₁, m₂)) = _ at he'
        rw [MulEquiv.apply_symm_apply, hconj] at he'
        have he1 : m₁ = weylW K * (pointsS2 K K g).1 * weylW K := congrArg Prod.fst he'
        have he2 : m₂ = weylW K * (pointsS2 K K g).2 * weylW K := congrArg Prod.snd he'
        have hm1' : (pointsS2 K K g).1 ∈ lowerSub K := (h1 _).mp (he1 ▸ hm1)
        have hm2' : (pointsS2 K K g).2 ∈ lowerSub K := (h1 _).mp (he2 ▸ hm2)
        exact ⟨pointsS2 K K g, ⟨hm1', hm2'⟩, (pointsS2 K K).symm_apply_apply g⟩
    · refine ⟨t⁻¹, (pointsS2 K K).injective ?_, fun (a : Lattice 2) => ?_⟩
      · change pointsS2 K K (((pointsS2 K K).symm (weylW K, weylW K))⁻¹ * (T_S2 K).τ t *
          (pointsS2 K K).symm (weylW K, weylW K)) = pointsS2 K K ((T_S2 K).τ t⁻¹)
        rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, T_S2_points, T_S2_points]
        apply Prod.ext <;> simp [weylW_inv, weylW_conj_diagInv]
      · change character (-a) t = character a t⁻¹
        rw [character_neg, character_inv]
  cascade := {![2, 0], ![0, 2]}
  recursion := cascade_S2

private theorem commute_ext_aux {A B : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (hG : G.Reductive) (hH : H.Reductive) (f : G.Hom H) (g : G.Point K)
    (z : Untwist K H.FirstExt) :
    (G.extUntwist hG.smooth).rep.onPoints g (PGL2.Transfer.twist f.pullExt z) =
      PGL2.Transfer.twist f.pullExt ((H.extUntwist hH.smooth).rep.onPoints (f.point g) z) :=
  PGL2.Transfer.commute f.pullExt f G.extAction H.extAction hG.smooth hH.smooth
    ((G.extAction.frobenius_factor_iff hG.smooth).mpr (G.extAction_frobenius hG.smooth))
    ((H.extAction.frobenius_factor_iff hH.smooth).mpr (H.extAction_frobenius hH.smooth))
    f.ext_over g z

omit [CharP K 2] [IsAlgClosed K] in
private theorem add_zero_smul_aux {V : Type} [AddCommGroup V] [Module K V]
    {a b c : K} (ha : a = c) (hb : b = 0) (x y : V) :
    a • x + b • y = c • x := by
  rw [ha, hb, zero_smul, add_zero]

private theorem act_pull_eig_aux {A B : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (hG : G.Reductive) (hH : H.Reductive) (f : G.Hom H) (g : G.Point K) (h : H.Point K)
    (hpt : f.point g = h) (x : Untwist K G.FirstExt) (y : Untwist K H.FirstExt)
    (hpull : x = PGL2.Transfer.twist f.pullExt y) (c : K)
    (heig : (H.extUntwist hH.smooth).rep.onPoints h y = c • y) :
    (G.extUntwist hG.smooth).rep.onPoints g x = c • x := by
  rw [hpull, commute_ext_aux K hG hH f g y, hpt, heig, map_smul]

private theorem act_mul_eig_aux {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} (hG : G.Reductive) (g : G.Point K)
    (x y : Untwist K G.FirstExt) (cx cy c : K) (hc : cx * cy = c)
    (hx : (G.extUntwist hG.smooth).rep.onPoints g x = cx • x)
    (hy : (G.extUntwist hG.smooth).rep.onPoints g y = cy • y) :
    (G.extUntwist hG.smooth).rep.onPoints g (x * y) = c • (x * y) := by
  rw [AlgebraAction.act_rep, map_mul, ← AlgebraAction.act_rep, ← AlgebraAction.act_rep,
    hx, hy, smul_mul_smul_comm, hc]

omit [IsAlgClosed K] in
private theorem untwist_eq_twist_aux {R S : Type} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (x : S) (y : R) (h : f y = x) :
    Untwist.of K S x = PGL2.Transfer.twist f (Untwist.of K R y) := by
  apply (Untwist.of K S).symm.injective
  exact h.symm

private theorem mem_extWeightSpace_of_eig {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
    (hG : G.Reductive) {q : ℕ} {a : F.P} {x : G.FirstExt}
    (hdeg : x ∈ G.FirstExtq q)
    (heig : ∀ t : TorusPoints K F.rank,
      (G.extUntwist hG.smooth).rep.onPoints (F.T.τ t) (Untwist.of K G.FirstExt x) =
        (character a t : K) • Untwist.of K G.FirstExt x) :
    Untwist.of K G.FirstExt x ∈ d.extWeightSpace hG q a := by
  refine ⟨hdeg, ?_⟩
  rw [SetLike.mem_coe, d.schemeWeight_eq, Flag.Data.weight, d.eig_iff]
  exact heig

private theorem sl2_u_weight (t : Kˣ) :
    ((SL2.group K).extUntwist (SL2.reductive K).smooth).rep.onPoints
      ((SL2.points K K).symm (diagInv t)) (PGL2.untwisted K (MvPolynomial.X 0)) =
    (t : K) • PGL2.untwisted K (MvPolynomial.X 0) := by
  change Bar.FiniteGroup.slice ((SL2.points K K).symm (diagInv t)).eval.toLinearMap
    ((PGL2.slUntwist K).ρ (PGL2.untwisted K (MvPolynomial.X 0))) = _
  rw [PGL2.untwisted_coaction K 0, map_add, Bar.FiniteGroup.slice_simple,
    Bar.FiniteGroup.slice_simple]
  have he : ((SL2.points K K).symm (diagInv t)).eval (PGL2.coefficient K 0 0) = (t : K) := by
    change ((SL2.points K K).symm (diagInv t)).eval (SL2.entry K 1 1) = (t : K)
    rw [← SL2.points_entry, MulEquiv.apply_symm_apply]; rfl
  have hb : ((SL2.points K K).symm (diagInv t)).eval (PGL2.coefficient K 0 1) = 0 := by
    change ((SL2.points K K).symm (diagInv t)).eval (SL2.entry K 0 1) = 0
    rw [← SL2.points_entry, MulEquiv.apply_symm_apply]; rfl
  exact add_zero_smul_aux K he hb _ _

attribute [local instance] finite_type_S2

private theorem u1_weight_S2 (t : TorusPoints K 2) :
    ((S2 K).extUntwist (reductiveS2 K).smooth).rep.onPoints ((T_S2 K).τ t)
      (Untwist.of K _ (cohomologyS2 K (u1 K))) =
    (t 0 : K) • Untwist.of K _ (cohomologyS2 K (u1 K)) := by
  have hpull := untwist_eq_twist_aux K (fstHom (SL2.group K) (SL2.group K)).pullExt
    (cohomologyS2 K (u1 K)) (SL2.cohomology K (MvPolynomial.X 0))
    ((fstHom_pullExt K (MvPolynomial.X 0)).trans
      (congrArg (cohomologyS2 K) (by rw [MvPolynomial.aeval_X]; rfl)))
  have hpt : (fstHom (SL2.group K) (SL2.group K)).point ((T_S2 K).τ t) =
      (SL2.points K K).symm (diagInv (t 0)) := by
    apply (SL2.points K K).injective
    rw [MulEquiv.apply_symm_apply]
    exact congrArg Prod.fst (T_S2_points K t)
  exact act_pull_eig_aux K (reductiveS2 K) (SL2.reductive K)
    (fstHom (SL2.group K) (SL2.group K)) ((T_S2 K).τ t) _ hpt _ _ hpull (t 0 : K)
    (sl2_u_weight K (t 0))

private theorem u2_weight_S2 (t : TorusPoints K 2) :
    ((S2 K).extUntwist (reductiveS2 K).smooth).rep.onPoints ((T_S2 K).τ t)
      (Untwist.of K _ (cohomologyS2 K (u2 K))) =
    (t 1 : K) • Untwist.of K _ (cohomologyS2 K (u2 K)) := by
  have hpull := untwist_eq_twist_aux K (sndHom (SL2.group K) (SL2.group K)).pullExt
    (cohomologyS2 K (u2 K)) (SL2.cohomology K (MvPolynomial.X 0))
    ((sndHom_pullExt K (MvPolynomial.X 0)).trans
      (congrArg (cohomologyS2 K) (by rw [MvPolynomial.aeval_X]; rfl)))
  have hpt : (sndHom (SL2.group K) (SL2.group K)).point ((T_S2 K).τ t) =
      (SL2.points K K).symm (diagInv (t 1)) := by
    apply (SL2.points K K).injective
    rw [MulEquiv.apply_symm_apply]
    exact congrArg Prod.snd (T_S2_points K t)
  exact act_pull_eig_aux K (reductiveS2 K) (SL2.reductive K)
    (sndHom (SL2.group K) (SL2.group K)) ((T_S2 K).τ t) _ hpt _ _ hpull (t 1 : K)
    (sl2_u_weight K (t 1))

/-- On `SL₂ × SL₂`, `u₁` has untwisted weight `![1, 0]`, `u₂` has untwisted weight `![0, 1]`,
and their product `u₁ * u₂` lies in the degree-2 weight space of weight `![1, 1]`. -/
theorem u1_u2_weight_S2 :
    Untwist.of K _ (cohomologyS2 K (u1 K * u2 K)) ∈
      (dataS2 K).extWeightSpace (reductiveS2 K) 2 ![1, 1] := by
  refine mem_extWeightSpace_of_eig K (dataS2 K) (reductiveS2 K)
    ((cohomologyS2_degree K 2 _).mpr
      ((MvPolynomial.isHomogeneous_X K 0).mul (MvPolynomial.isHomogeneous_X K 2)))
    (fun (t : TorusPoints K 2) => ?_)
  have hmul : Untwist.of K _ (cohomologyS2 K (u1 K * u2 K)) =
      Untwist.of K _ (cohomologyS2 K (u1 K)) * Untwist.of K _ (cohomologyS2 K (u2 K)) :=
    (congrArg (Untwist.of K _) (map_mul (cohomologyS2 K) _ _)).trans
      (map_mul (Untwist.of K _) _ _)
  have hch : (t 0 : K) * (t 1 : K) = (character ![1, 1] t : K) := by
    rw [character_two]; simp
  exact (congrArg _ hmul).trans
    ((act_mul_eig_aux K (reductiveS2 K) ((T_S2 K).τ t) _ _ _ _ _ hch
      (u1_weight_S2 K t) (u2_weight_S2 K t)).trans (congrArg _ hmul.symm))

end
end CharTwo.Coupled
