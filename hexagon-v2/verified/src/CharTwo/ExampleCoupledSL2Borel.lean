import CharTwo.ExampleCoupledSL2Prod
import Mathlib.GroupTheory.Solvable
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Explicit Borel subgroups of SL₂ and connectedness of products

Over an algebraically closed field of characteristic two, the lower and upper
triangular subgroups `B⁻` and `B⁺` of `SL₂(K)` are closed, connected, and
maximal among all solvable subgroups of `SL₂(K)`. We also record Zariski
connectedness of products of connected subsets.
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup Polynomial

section Matrices

variable {K : Type} [Field K]

def diagInv (t : Kˣ) : SL2.Mat K :=
  SL2.matrix ((t⁻¹ : Kˣ) : K) 0 0 (t : K) (by simp)

def lowerMat (t : Kˣ) (c : K) : SL2.Mat K :=
  SL2.matrix ((t⁻¹ : Kˣ) : K) 0 c (t : K) (by simp)

def upperMat (t : Kˣ) (b : K) : SL2.Mat K :=
  SL2.matrix ((t⁻¹ : Kˣ) : K) b 0 (t : K) (by simp)

def weylW (K : Type) [Field K] [CharP K 2] : SL2.Mat K :=
  SL2.matrix 0 1 1 0 (by rw [mul_zero, mul_one, zero_sub, CharTwo.neg_eq])

theorem diagInv_one : diagInv (1 : Kˣ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagInv, SL2.matrix]

theorem diagInv_mul (s t : Kˣ) : diagInv (s * t) = diagInv s * diagInv t := by
  ext i j
  rw [SL2.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [diagInv, SL2.matrix, mul_comm]

theorem diagInv_inv (t : Kˣ) : (diagInv t)⁻¹ = diagInv t⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← diagInv_mul, mul_inv_cancel, diagInv_one])

theorem weylW_sq [CharP K 2] : weylW K * weylW K = 1 := by
  ext i j
  rw [SL2.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [weylW, SL2.matrix]

theorem weylW_inv [CharP K 2] : (weylW K)⁻¹ = weylW K :=
  inv_eq_of_mul_eq_one_right (weylW_sq (K := K))

theorem weylW_conj_inv [CharP K 2] (g : SL2.Mat K) :
    weylW K * (weylW K * g * weylW K) * weylW K = g := by
  rw [← mul_assoc (weylW K), ← mul_assoc (weylW K), weylW_sq, one_mul, mul_assoc, weylW_sq, mul_one]

theorem weylW_conj_diagInv [CharP K 2] (t : Kˣ) :
    weylW K * diagInv t * weylW K = diagInv t⁻¹ := by
  ext i j
  rw [SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [weylW, diagInv, SL2.matrix]

theorem lowerMat_decomp (t : Kˣ) (c : K) :
    lowerMat t c = diagInv t * lowerMat 1 ((t⁻¹ : Kˣ) * c) := by
  ext i j
  rw [SL2.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [lowerMat, diagInv, SL2.matrix]

theorem upperMat_decomp (t : Kˣ) (b : K) :
    upperMat t b = diagInv t * upperMat 1 ((t : K) * b) := by
  ext i j
  rw [SL2.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [upperMat, diagInv, SL2.matrix]

def lowerSub (K : Type) [Field K] : Subgroup (SL2.Mat K) where
  carrier := {g | g 0 1 = 0}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change (x * y) 0 1 = 0
    rw [SL2.mul_apply, hx, hy, mul_zero, zero_mul, add_zero]
  inv_mem' {x} hx := by
    change (x⁻¹) 0 1 = 0
    have h1 : (x⁻¹ * x) 0 1 = 0 := by rw [inv_mul_cancel]; rfl
    have hdet : x 0 0 * x 1 1 = 1 := by
      have hd := SL2.determinant x
      rw [hx, zero_mul, sub_zero] at hd
      exact hd
    have hx11 : x 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
    rw [SL2.mul_apply, hx, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right hx11

def upperSub (K : Type) [Field K] : Subgroup (SL2.Mat K) where
  carrier := {g | g 1 0 = 0}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change (x * y) 1 0 = 0
    rw [SL2.mul_apply, hx, hy, mul_zero, zero_mul, add_zero]
  inv_mem' {x} hx := by
    change (x⁻¹) 1 0 = 0
    have h1 : (x⁻¹ * x) 1 0 = 0 := by rw [inv_mul_cancel]; rfl
    have hdet : x 0 0 * x 1 1 = 1 := by
      have hd := SL2.determinant x
      rw [hx, mul_zero, sub_zero] at hd
      exact hd
    have hx00 : x 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    rw [SL2.mul_apply, hx, mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hx00

theorem mem_lowerSub_iff (g : SL2.Mat K) :
    g ∈ lowerSub K ↔ ∃ (t : Kˣ) (c : K), g = lowerMat t c := by
  constructor
  · intro hg
    have hd := SL2.determinant g
    rw [show g 0 1 = 0 from hg, zero_mul, sub_zero] at hd
    have ht : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hd
    let t : Kˣ := Units.mk0 (g 1 1) ht
    have h00 : g 0 0 = ((t⁻¹ : Kˣ) : K) := by
      apply mul_right_cancel₀ ht
      rw [hd]
      exact (Units.inv_mul t).symm
    refine ⟨t, g 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact hg
    · rfl
    · rfl
  · rintro ⟨t, c, rfl⟩; rfl

theorem mem_upperSub_iff (g : SL2.Mat K) :
    g ∈ upperSub K ↔ ∃ (t : Kˣ) (b : K), g = upperMat t b := by
  constructor
  · intro hg
    have hd := SL2.determinant g
    rw [show g 1 0 = 0 from hg, mul_zero, sub_zero] at hd
    have ht : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hd
    let t : Kˣ := Units.mk0 (g 1 1) ht
    have h00 : g 0 0 = ((t⁻¹ : Kˣ) : K) := by
      apply mul_right_cancel₀ ht
      rw [hd]
      exact (Units.inv_mul t).symm
    refine ⟨t, g 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · rfl
    · exact hg
    · rfl
  · rintro ⟨t, b, rfl⟩; rfl

theorem weylW_conj_lowerSub [CharP K 2] (g : SL2.Mat K) :
    weylW K * g * weylW K ∈ lowerSub K ↔ g ∈ upperSub K := by
  change (weylW K * g * weylW K) 0 1 = 0 ↔ g 1 0 = 0
  rw [SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
  simp [weylW, SL2.matrix]

theorem lowerSub_solvable (K : Type) [Field K] : Group.IsSolvable (lowerSub K) := by
  have h11 (x : lowerSub K) : x.val 1 1 ≠ 0 := by
    have hd := SL2.determinant x.val
    rw [show x.val 0 1 = 0 from x.prop, zero_mul, sub_zero] at hd
    exact right_ne_zero_of_mul_eq_one hd
  let φ : lowerSub K →* Kˣ :=
    { toFun := fun x => Units.mk0 (x.val 1 1) (h11 x)
      map_one' := Units.ext rfl
      map_mul' := fun x y => Units.ext (by
        change (x.val * y.val) 1 1 = x.val 1 1 * y.val 1 1
        rw [SL2.mul_apply, show y.val 0 1 = 0 from y.prop, mul_zero, zero_add]) }
  have hcomm : ∀ a b : φ.ker, a * b = b * a := by
    intro a b
    apply Subtype.ext
    apply Subtype.ext
    have ha11 : a.val.val 1 1 = 1 := congrArg Units.val a.prop
    have hb11 : b.val.val 1 1 = 1 := congrArg Units.val b.prop
    have ha01 : a.val.val 0 1 = 0 := a.val.prop
    have hb01 : b.val.val 0 1 = 0 := b.val.prop
    have ha00 : a.val.val 0 0 = 1 := by
      have hd := SL2.determinant a.val.val
      rw [ha01, zero_mul, sub_zero, ha11, mul_one] at hd; exact hd
    have hb00 : b.val.val 0 0 = 1 := by
      have hd := SL2.determinant b.val.val
      rw [hb01, zero_mul, sub_zero, hb11, mul_one] at hd; exact hd
    ext i j
    change (a.val.val * b.val.val) i j = (b.val.val * a.val.val) i j
    rw [SL2.mul_apply, SL2.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [ha00, ha01, ha11, hb00, hb01, hb11, add_comm]
  have hds1 : Subgroup.derivedSeries (lowerSub K) 1 ≤ φ.ker := by
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero, Subgroup.commutator_le]
    intro x _ y _
    change φ (x * y * x⁻¹ * y⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (φ x) (φ y), mul_assoc (φ y),
      mul_inv_cancel, mul_one, mul_inv_cancel]
  have hds2 : Subgroup.derivedSeries (lowerSub K) 2 = ⊥ := by
    rw [Subgroup.derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
    intro x hx y hy
    have hxy := hcomm ⟨x, hds1 hx⟩ ⟨y, hds1 hy⟩
    have hxy' : x * y = y * x := congrArg Subtype.val hxy
    rw [Subgroup.mem_bot, commutatorElement_def, hxy', mul_inv_cancel_right, mul_inv_cancel]
  exact ⟨⟨2, hds2⟩⟩

theorem upperSub_solvable (K : Type) [Field K] [CharP K 2] : Group.IsSolvable (upperSub K) := by
  let e : upperSub K ≃* lowerSub K :=
    { toFun := fun g => ⟨weylW K * g.val * weylW K, (weylW_conj_lowerSub g.val).mpr g.prop⟩
      invFun := fun g => ⟨weylW K * g.val * weylW K, by
        rw [← weylW_conj_lowerSub, weylW_conj_inv]; exact g.prop⟩
      left_inv := fun g => Subtype.ext (weylW_conj_inv g.val)
      right_inv := fun g => Subtype.ext (weylW_conj_inv g.val)
      map_mul' := fun x y => Subtype.ext (by
        change weylW K * (x.val * y.val) * weylW K =
          (weylW K * x.val * weylW K) * (weylW K * y.val * weylW K)
        calc
          weylW K * (x.val * y.val) * weylW K
              = weylW K * x.val * (weylW K * weylW K) * y.val * weylW K := by
            rw [weylW_sq]; simp only [mul_assoc, mul_one]
          _ = (weylW K * x.val * weylW K) * (weylW K * y.val * weylW K) := by
            simp only [mul_assoc]) }
  let := lowerSub_solvable K
  exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

variable [CharP K 2] [IsAlgClosed K]

theorem exists_unit_sq_ne_one : ∃ t : Kˣ, (t : K) ^ 2 + 1 ≠ 0 := by
  have hfin : ({0, 1} : Set K).Finite := Set.toFinite _
  obtain ⟨r, hr⟩ := hfin.exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
  refine ⟨Units.mk0 r hr.1, fun h => hr.2 ?_⟩
  have h2 : (r + 1) ^ 2 = 0 := by
    rw [CharTwo.add_sq, one_pow]; exact h
  have h1 : r + 1 = 0 := sq_eq_zero_iff.mp h2
  have := congrArg (· + 1) h1
  simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this

theorem lowerSub_max_solvable (H : Subgroup (SL2.Mat K)) [Group.IsSolvable H]
    (hle : lowerSub K ≤ H) : H = lowerSub K := by
  apply le_antisymm _ hle
  by_contra hnot
  obtain ⟨g, hgH, hgnot⟩ := Set.not_subset.mp hnot
  have hb : g 0 1 ≠ 0 := hgnot
  let x1 : SL2.Mat K := lowerMat 1 (g 1 1 * (g 0 1)⁻¹)
  let x2 : SL2.Mat K := lowerMat 1 (g 0 0 * (g 0 1)⁻¹)
  let t : Kˣ := Units.mk0 (g 0 1) hb
  let d : SL2.Mat K := diagInv t
  have hw_eq : d * x1 * g * x2 = weylW K := by
    have hd := SL2.determinant g
    have hd' : g 0 0 * g 1 1 + g 0 1 * g 1 0 = 1 := by
      rwa [CharTwo.sub_eq_add] at hd
    have h00 : (d * x1 * g * x2) 0 0 = 0 := by
      rw [SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
      simp [d, x1, x2, t, diagInv, lowerMat, SL2.matrix]
      have h : (g 0 1)⁻¹ * g 0 0 + (g 0 1)⁻¹ * g 0 1 * (g 0 0 * (g 0 1)⁻¹) =
          (g 0 1)⁻¹ * g 0 0 + (g 0 1)⁻¹ * g 0 0 := by
        rw [inv_mul_cancel₀ hb, one_mul, mul_comm]
      rw [h]; exact CharTwo.add_self_eq_zero ((g 0 1)⁻¹ * g 0 0)
    have h01 : (d * x1 * g * x2) 0 1 = 1 := by
      rw [SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
      simp [d, x1, x2, t, diagInv, lowerMat, SL2.matrix, inv_mul_cancel₀ hb]
    have h10 : (d * x1 * g * x2) 1 0 = 1 := by
      rw [SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
      simp [d, x1, x2, t, diagInv, lowerMat, SL2.matrix]
      have h1 : g 0 1 * (g 1 1 * (g 0 1)⁻¹) = g 1 1 := by
        rw [mul_comm (g 1 1), ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
      rw [h1, mul_comm (g 1 1) (g 0 1), CharTwo.add_self_eq_zero, zero_mul, add_zero,
        mul_comm (g 1 1), hd']
    have h11 : (d * x1 * g * x2) 1 1 = 0 := by
      rw [SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
      simp [d, x1, x2, t, diagInv, lowerMat, SL2.matrix]
      have h1 : g 0 1 * (g 1 1 * (g 0 1)⁻¹) = g 1 1 := by
        rw [mul_comm (g 1 1), ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
      rw [h1, mul_comm (g 1 1) (g 0 1), CharTwo.add_self_eq_zero]
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hwH : weylW K ∈ H := by
    rw [← hw_eq]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hle (by rfl)) (hle (by rfl))) hgH) (hle (by rfl))
  have hupH : upperSub K ≤ H := by
    intro u hu
    have hconj : weylW K * u * weylW K ∈ H := hle ((weylW_conj_lowerSub u).mpr hu)
    rw [← weylW_conj_inv u]
    exact H.mul_mem (H.mul_mem hwH hconj) hwH
  obtain ⟨t₀, ht₀⟩ := exists_unit_sq_ne_one (K := K)
  have ht₀_inv : ((t₀⁻¹ : Kˣ) : K) ^ 2 + 1 ≠ 0 := by
    intro h
    apply ht₀
    have h1 := congrArg ((t₀ : K) ^ 2 * ·) h
    rw [mul_zero, mul_add, mul_one, ← mul_pow, Units.mul_inv, one_pow, add_comm] at h1
    exact h1
  have hstep : ∀ n : ℕ, lowerSub K ≤ (Subgroup.derivedSeries H n).map H.subtype ∧
      upperSub K ≤ (Subgroup.derivedSeries H n).map H.subtype := by
    intro n
    induction n with
    | zero =>
      have htop : (Subgroup.derivedSeries H 0).map H.subtype = H := by
        rw [Subgroup.derivedSeries_zero]
        ext y; simp
      rw [htop]
      exact ⟨hle, hupH⟩
    | succ n ih =>
      let M := (Subgroup.derivedSeries H n).map H.subtype
      have hcomm_eq : (Subgroup.derivedSeries H (n + 1)).map H.subtype = ⁅M, M⁆ := by
        rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator]
      rw [hcomm_eq]
      have hloM : lowerSub K ≤ M := ih.1
      have hupM : upperSub K ≤ M := ih.2
      have hlo1 (x : K) : lowerMat 1 x ∈ ⁅M, M⁆ := by
        let c := ((t₀ : K) ^ 2 + 1)⁻¹ * x
        have hcalc : diagInv t₀ * lowerMat 1 c * (diagInv t₀)⁻¹ * (lowerMat 1 c)⁻¹ =
            lowerMat 1 x := by
          have hlinv : (lowerMat (1 : Kˣ) c)⁻¹ = lowerMat 1 c :=
            inv_eq_of_mul_eq_one_right (by
              ext i j; rw [SL2.mul_apply]
              fin_cases i <;> fin_cases j <;> simp [lowerMat, SL2.matrix, CharTwo.add_self_eq_zero])
          rw [diagInv_inv, hlinv]
          ext i j
          rw [SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
          fin_cases i <;> fin_cases j <;>
            simp [diagInv, lowerMat, SL2.matrix, c]
          · calc
              (t₀ : K) * c * (t₀ : K) + c = ((t₀ : K) ^ 2 + 1) * c := by ring
              _ = x := mul_inv_cancel_left₀ ht₀ x
        rw [← hcalc]
        exact Subgroup.commutator_mem_commutator (hloM (by rfl)) (hloM (by rfl))
      have hup1 (x : K) : upperMat 1 x ∈ ⁅M, M⁆ := by
        let b := (((t₀⁻¹ : Kˣ) : K) ^ 2 + 1)⁻¹ * x
        have hcalc : diagInv t₀ * upperMat 1 b * (diagInv t₀)⁻¹ * (upperMat 1 b)⁻¹ =
            upperMat 1 x := by
          have huinv : (upperMat (1 : Kˣ) b)⁻¹ = upperMat 1 b :=
            inv_eq_of_mul_eq_one_right (by
              ext i j; rw [SL2.mul_apply]
              fin_cases i <;> fin_cases j <;> simp [upperMat, SL2.matrix, CharTwo.add_self_eq_zero])
          rw [diagInv_inv, huinv]
          ext i j
          rw [SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
          fin_cases i <;> fin_cases j <;>
            simp [diagInv, upperMat, SL2.matrix, b]
          · have hinv : ((t₀ : K) ^ 2)⁻¹ = ((t₀⁻¹ : Kˣ) : K) ^ 2 := by
              rw [Units.val_inv_eq_inv_val, inv_pow]
            calc
              (((t₀ : K) ^ 2)⁻¹ + 1)⁻¹ * x + (t₀ : K)⁻¹ * ((((t₀ : K) ^ 2)⁻¹ + 1)⁻¹ * x) * (t₀ : K)⁻¹
                  = (((t₀⁻¹ : Kˣ) : K) ^ 2 + 1) * ((((t₀⁻¹ : Kˣ) : K) ^ 2 + 1)⁻¹ * x) := by
                rw [hinv]; simp only [Units.val_inv_eq_inv_val]; ring
              _ = x := mul_inv_cancel_left₀ ht₀_inv x
        rw [← hcalc]
        exact Subgroup.commutator_mem_commutator (hloM (by rfl)) (hupM (by rfl))
      have hw_in : weylW K ∈ ⁅M, M⁆ := by
        have hcalc : upperMat (1 : Kˣ) 1 * lowerMat 1 1 * upperMat 1 1 = weylW K := by
          ext i j
          rw [SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
          fin_cases i <;> fin_cases j <;>
            simp [upperMat, lowerMat, weylW, SL2.matrix, CharTwo.add_self_eq_zero]
        rw [← hcalc]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hup1 1) (hlo1 1)) (hup1 1)
      have hdiag_in (t : Kˣ) : diagInv t ∈ ⁅M, M⁆ := by
        have hcalc : upperMat 1 ((t⁻¹ : Kˣ) : K) * lowerMat 1 (t : K) *
            upperMat 1 ((t⁻¹ : Kˣ) : K) * weylW K = diagInv t := by
          ext i j
          rw [SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply, SL2.mul_apply]
          fin_cases i <;> fin_cases j <;>
            simp [upperMat, lowerMat, weylW, diagInv, SL2.matrix, CharTwo.add_self_eq_zero]
        rw [← hcalc]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
          (hup1 _) (hlo1 _)) (hup1 _)) hw_in
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · obtain ⟨t, c, rfl⟩ := (mem_lowerSub_iff y).mp hy
        rw [lowerMat_decomp]
        exact Subgroup.mul_mem _ (hdiag_in t) (hlo1 _)
      · obtain ⟨t, b, rfl⟩ := (mem_upperSub_iff y).mp hy
        rw [upperMat_decomp]
        exact Subgroup.mul_mem _ (hdiag_in t) (hup1 _)
  obtain ⟨⟨n, hn⟩⟩ := ‹Group.IsSolvable H›
  have h1 : upperMat (1 : Kˣ) 1 ∈ (Subgroup.derivedSeries H n).map H.subtype := (hstep n).2 (by rfl)
  rw [hn, Subgroup.map_bot, Subgroup.mem_bot] at h1
  have h01 := congrArg (fun m : SL2.Mat K => m 0 1) h1
  exact one_ne_zero h01

theorem upperSub_max_solvable (H : Subgroup (SL2.Mat K)) [Group.IsSolvable H]
    (hle : upperSub K ≤ H) : H = upperSub K := by
  let conjW : SL2.Mat K ≃* SL2.Mat K :=
    { toFun := fun g => weylW K * g * weylW K
      invFun := fun g => weylW K * g * weylW K
      left_inv := fun g => weylW_conj_inv g
      right_inv := fun g => weylW_conj_inv g
      map_mul' := fun x y => by
        calc
          weylW K * (x * y) * weylW K
              = weylW K * x * (weylW K * weylW K) * y * weylW K := by
            rw [weylW_sq]; simp only [mul_assoc, mul_one]
          _ = (weylW K * x * weylW K) * (weylW K * y * weylW K) := by simp only [mul_assoc] }
  let H' := H.map conjW.toMonoidHom
  have hsol : Group.IsSolvable H' :=
    Group.isSolvable_of_surjective (f := (conjW.subgroupMap H).toMonoidHom)
      (conjW.subgroupMap H).surjective
  have hle' : lowerSub K ≤ H' := by
    intro g hg
    refine ⟨conjW g, hle ((weylW_conj_lowerSub (conjW g)).mp ?_), conjW.left_inv g⟩
    change weylW K * (weylW K * g * weylW K) * weylW K ∈ lowerSub K
    rw [weylW_conj_inv]; exact hg
  have heq := lowerSub_max_solvable H' hle'
  ext g
  constructor
  · intro hg
    have hm : conjW g ∈ lowerSub K := by rw [← heq]; exact ⟨g, hg, rfl⟩
    exact (weylW_conj_lowerSub g).mp hm
  · exact fun hg => hle hg

end Matrices

section Connectedness

variable (K : Type) [Field K] [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem eval_diagInv_poly (a : SL2.Coord K) :
    ∃ (N : ℕ) (p : K[X]), ∀ t : Kˣ,
      ((t : K) ^ N) * ((SL2.points K K).symm (diagInv t)).eval a = p.eval (t : K) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (SL2.ideal K) a
  induction f using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0, C r, fun t => ?_⟩
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, pow_zero, one_mul,
      eval_C, Algebra.algebraMap_self_apply]
  | add f g hf hg =>
    obtain ⟨N₁, p₁, hp₁⟩ := hf
    obtain ⟨N₂, p₂, hp₂⟩ := hg
    refine ⟨N₁ + N₂, X ^ N₂ * p₁ + X ^ N₁ * p₂, fun t => ?_⟩
    rw [map_add, map_add, mul_add, eval_add, eval_mul, eval_mul, eval_pow, eval_pow,
      eval_X, ← hp₁, ← hp₂]
    ring
  | mul_X f ij hf =>
    obtain ⟨N, p, hp⟩ := hf
    have heval (i j : Fin 2) (t : Kˣ) :
        ((SL2.points K K).symm (diagInv t)).eval (SL2.entry K i j) = (diagInv t) i j := by
      have h := SL2.points_entry K ((SL2.points K K).symm (diagInv t)) i j
      rw [MulEquiv.apply_symm_apply] at h
      exact h.symm
    rcases ij with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · refine ⟨N + 1, p, fun t => ?_⟩
      change (t : K) ^ (N + 1) * ((SL2.points K K).symm (diagInv t)).eval
        (SL2.quotient K (f * MvPolynomial.X (0, 0))) = _
      rw [map_mul, show SL2.quotient K (MvPolynomial.X (0, 0)) = SL2.entry K 0 0 from rfl,
        map_mul, heval 0 0]
      change (t : K) ^ (N + 1) * (((SL2.points K K).symm (diagInv t)).eval _ * ((t⁻¹ : Kˣ) : K)) = _
      rw [Units.val_inv_eq_inv_val, pow_succ, ← hp]
      have ht : (t : K) ≠ 0 := t.ne_zero
      field_simp [ht]
    · refine ⟨N, 0, fun t => ?_⟩
      change (t : K) ^ N * ((SL2.points K K).symm (diagInv t)).eval
        (SL2.quotient K (f * MvPolynomial.X (0, 1))) = _
      rw [map_mul, show SL2.quotient K (MvPolynomial.X (0, 1)) = SL2.entry K 0 1 from rfl,
        map_mul, heval 0 1]
      change (t : K) ^ N * (_ * 0) = _
      simp
    · refine ⟨N, 0, fun t => ?_⟩
      change (t : K) ^ N * ((SL2.points K K).symm (diagInv t)).eval
        (SL2.quotient K (f * MvPolynomial.X (1, 0))) = _
      rw [map_mul, show SL2.quotient K (MvPolynomial.X (1, 0)) = SL2.entry K 1 0 from rfl,
        map_mul, heval 1 0]
      change (t : K) ^ N * (_ * 0) = _
      simp
    · refine ⟨N, p * X, fun t => ?_⟩
      change (t : K) ^ N * ((SL2.points K K).symm (diagInv t)).eval
        (SL2.quotient K (f * MvPolynomial.X (1, 1))) = _
      rw [map_mul, show SL2.quotient K (MvPolynomial.X (1, 1)) = SL2.entry K 1 1 from rfl,
        map_mul, heval 1 1]
      change (t : K) ^ N * (((SL2.points K K).symm (diagInv t)).eval _ * (t : K)) = _
      rw [eval_mul, eval_X, ← hp]; ring

omit [IsAlgClosed K] in
private theorem regular_diagInv_poly {f : (SL2.group K).Point K → K} (hf : (SL2.group K).Regular f) :
    ∃ (N : ℕ) (p : K[X]), ∀ t : Kˣ,
      ((t : K) ^ N) * f ((SL2.points K K).symm (diagInv t)) = p.eval (t : K) := by
  obtain ⟨n, a, c, h⟩ := hf
  choose Ns ps hps using fun i => eval_diagInv_poly K (a i)
  let N := Finset.univ.sup Ns
  refine ⟨N, ∑ i, C (c i) * X ^ (N - Ns i) * ps i, fun t => ?_⟩
  rw [h, Finset.mul_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : Ns i ≤ N := Finset.le_sup (Finset.mem_univ i)
  rw [eval_mul, eval_mul, eval_C, eval_pow, eval_X, ← hps i]
  have hpow : (t : K) ^ N = (t : K) ^ (N - Ns i) * (t : K) ^ (Ns i) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]; ring

theorem diagInv_connected :
    (SL2.group K).Connected (Set.range fun t : Kˣ => (SL2.points K K).symm (diagInv t)) := by
  refine ⟨⟨1, 1, by dsimp only; rw [diagInv_one, map_one]⟩, fun U V hU hV hcov hdisj => ?_⟩
  have side (U V : Set ((SL2.group K).Point K))
      (hU : (SL2.group K).Closed U) (hV : (SL2.group K).Closed V)
      (hcov : Set.range (fun t : Kˣ => (SL2.points K K).symm (diagInv t)) ⊆ U ∪ V)
      (h1 : (1 : (SL2.group K).Point K) ∉ V) :
      Set.range (fun t : Kˣ => (SL2.points K K).symm (diagInv t)) ⊆ U := by
    rintro _ ⟨t₀, rfl⟩
    by_contra hnot
    obtain ⟨f, hf, hft, hfU⟩ := hU _ hnot
    obtain ⟨g, hg, hg1, hgV⟩ := hV 1 h1
    obtain ⟨N₁, p, hp⟩ := regular_diagInv_poly K hf
    obtain ⟨N₂, q, hq⟩ := regular_diagInv_poly K hg
    have hmul : X * (p * q) = 0 := by
      apply Polynomial.funext
      intro r
      rw [eval_mul, eval_mul, eval_X, eval_zero]
      by_cases hr : r = 0
      · rw [hr, zero_mul]
      · let t : Kˣ := Units.mk0 r hr
        rw [show r = (t : K) from rfl, ← hp t, ← hq t]
        rcases hcov ⟨t, rfl⟩ with h | h
        · rw [hfU _ h, mul_zero, zero_mul, mul_zero]
        · rw [hgV _ h, mul_zero, mul_zero, mul_zero]
    have hpq : p * q = 0 := (mul_eq_zero.mp hmul).resolve_left Polynomial.X_ne_zero
    rcases mul_eq_zero.mp hpq with rfl | rfl
    · have h0 := hp t₀
      rw [eval_zero] at h0
      exact hft ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ t₀.ne_zero))
    · have h0 := hq 1
      rw [eval_zero, Units.val_one, one_pow, one_mul, diagInv_one, map_one] at h0
      exact hg1 h0
  by_cases h1 : (1 : (SL2.group K).Point K) ∈ V
  · right
    refine side V U hV hU (by rw [Set.union_comm]; exact hcov) fun h1U => ?_
    have hm : (1 : (SL2.group K).Point K) ∈
        Set.range (fun t : Kˣ => (SL2.points K K).symm (diagInv t)) ∩ U ∩ V :=
      ⟨⟨⟨1, by dsimp only; rw [diagInv_one, map_one]⟩, h1U⟩, h1⟩
    exact Set.notMem_empty _ (hdisj ▸ hm)
  · exact Or.inl (side U V hU hV hcov h1)

private theorem lowerSlice_connected (t : Kˣ) :
    (SL2.group K).Connected (Set.range fun c : K => (SL2.points K K).symm (lowerMat t c)) := by
  have eval_poly (a : SL2.Coord K) :
      ∃ p : K[X], ∀ c : K, ((SL2.points K K).symm (lowerMat t c)).eval a = p.eval c := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (SL2.ideal K) a
    induction f using MvPolynomial.induction_on with
    | C r =>
      refine ⟨C r, fun c => ?_⟩
      rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, eval_C,
        Algebra.algebraMap_self_apply]
    | add f g hf hg =>
      obtain ⟨p, hp⟩ := hf
      obtain ⟨q, hq⟩ := hg
      exact ⟨p + q, fun c => by rw [map_add, map_add, eval_add, hp, hq]⟩
    | mul_X f ij hf =>
      obtain ⟨p, hp⟩ := hf
      have heval (i j : Fin 2) (c : K) :
          ((SL2.points K K).symm (lowerMat t c)).eval (SL2.entry K i j) =
            (lowerMat t c) i j := by
        have h := SL2.points_entry K ((SL2.points K K).symm (lowerMat t c)) i j
        rw [MulEquiv.apply_symm_apply] at h; exact h.symm
      rcases ij with ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · exact ⟨p * C ((t⁻¹ : Kˣ) : K), fun c => by
          change ((SL2.points K K).symm (lowerMat t c)).eval
            (SL2.quotient K (f * MvPolynomial.X (0, 0))) = _
          rw [map_mul, show SL2.quotient K (MvPolynomial.X (0, 0)) = SL2.entry K 0 0 from rfl,
            map_mul, heval 0 0, eval_mul, eval_C, hp]; rfl⟩
      · exact ⟨0, fun c => by
          change ((SL2.points K K).symm (lowerMat t c)).eval
            (SL2.quotient K (f * MvPolynomial.X (0, 1))) = _
          rw [map_mul, show SL2.quotient K (MvPolynomial.X (0, 1)) = SL2.entry K 0 1 from rfl,
            map_mul, heval 0 1]; change _ * 0 = _; simp⟩
      · exact ⟨p * X, fun c => by
          change ((SL2.points K K).symm (lowerMat t c)).eval
            (SL2.quotient K (f * MvPolynomial.X (1, 0))) = _
          rw [map_mul, show SL2.quotient K (MvPolynomial.X (1, 0)) = SL2.entry K 1 0 from rfl,
            map_mul, heval 1 0, eval_mul, eval_X, hp]; rfl⟩
      · exact ⟨p * C (t : K), fun c => by
          change ((SL2.points K K).symm (lowerMat t c)).eval
            (SL2.quotient K (f * MvPolynomial.X (1, 1))) = _
          rw [map_mul, show SL2.quotient K (MvPolynomial.X (1, 1)) = SL2.entry K 1 1 from rfl,
            map_mul, heval 1 1, eval_mul, eval_C, hp]; rfl⟩
  have reg_poly {f : (SL2.group K).Point K → K} (hf : (SL2.group K).Regular f) :
      ∃ p : K[X], ∀ c : K, f ((SL2.points K K).symm (lowerMat t c)) = p.eval c := by
    obtain ⟨n, a, coeff, h⟩ := hf
    choose ps hps using fun i => eval_poly (a i)
    refine ⟨∑ i, C (coeff i) * ps i, fun c => ?_⟩
    rw [h, eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C, hps]
  let z0 := (SL2.points K K).symm (lowerMat t 0)
  refine ⟨⟨z0, 0, rfl⟩, fun U V hU hV hcov hdisj => ?_⟩
  have side (U V : Set ((SL2.group K).Point K))
      (hU : (SL2.group K).Closed U) (hV : (SL2.group K).Closed V)
      (hcov : Set.range (fun c : K => (SL2.points K K).symm (lowerMat t c)) ⊆ U ∪ V)
      (h0 : z0 ∉ V) :
      Set.range (fun c : K => (SL2.points K K).symm (lowerMat t c)) ⊆ U := by
    rintro _ ⟨c₀, rfl⟩
    by_contra hnot
    obtain ⟨f, hf, hfc, hfU⟩ := hU _ hnot
    obtain ⟨g, hg, hg0, hgV⟩ := hV z0 h0
    obtain ⟨p, hp⟩ := reg_poly hf
    obtain ⟨q, hq⟩ := reg_poly hg
    have hpq : p * q = 0 := by
      apply Polynomial.funext
      intro c
      rw [eval_mul, eval_zero, ← hp, ← hq]
      rcases hcov ⟨c, rfl⟩ with h | h
      · rw [hfU _ h, zero_mul]
      · rw [hgV _ h, mul_zero]
    rcases mul_eq_zero.mp hpq with rfl | rfl
    · exact hfc (by rw [hp, eval_zero])
    · exact hg0 (by rw [show z0 = (SL2.points K K).symm (lowerMat t 0) from rfl, hq, eval_zero])
  by_cases h0 : z0 ∈ V
  · right
    refine side V U hV hU (by rw [Set.union_comm]; exact hcov) fun h0U => ?_
    have hm : z0 ∈ Set.range (fun c : K => (SL2.points K K).symm (lowerMat t c)) ∩ U ∩ V :=
      ⟨⟨⟨0, rfl⟩, h0U⟩, h0⟩
    exact Set.notMem_empty _ (hdisj ▸ hm)
  · exact Or.inl (side U V hU hV hcov h0)

theorem lowerSub_connected :
    (SL2.group K).Connected
      (((lowerSub K).map (SL2.points K K).symm.toMonoidHom : Set ((SL2.group K).Point K))) := by
  let B : Set ((SL2.group K).Point K) :=
    ((lowerSub K).map (SL2.points K K).symm.toMonoidHom : Set ((SL2.group K).Point K))
  change (SL2.group K).Connected B
  refine ⟨⟨1, Subgroup.one_mem _⟩, fun U V hU hV hcov hdisj => ?_⟩
  have hT_sub : Set.range (fun t : Kˣ => (SL2.points K K).symm (diagInv t)) ⊆ B := by
    rintro _ ⟨t, rfl⟩; exact ⟨diagInv t, by rfl, rfl⟩
  have hT_disj :
      Set.range (fun t : Kˣ => (SL2.points K K).symm (diagInv t)) ∩ U ∩ V = ∅ :=
    Set.eq_empty_of_subset_empty (hdisj ▸ Set.inter_subset_inter_left V
      (Set.inter_subset_inter_left U hT_sub))
  have hT := (diagInv_connected K).2 U V hU hV (hT_sub.trans hcov) hT_disj
  have extend (W W' : Set ((SL2.group K).Point K))
      (hW : (SL2.group K).Closed W) (hW' : (SL2.group K).Closed W')
      (hcov' : B ⊆ W ∪ W') (hdisj' : B ∩ W ∩ W' = ∅)
      (hTW : Set.range (fun t : Kˣ => (SL2.points K K).symm (diagInv t)) ⊆ W) : B ⊆ W := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨t, c, rfl⟩ := (mem_lowerSub_iff g).mp hg
    have hS_sub : Set.range (fun x : K => (SL2.points K K).symm (lowerMat t x)) ⊆ B := by
      rintro _ ⟨x, rfl⟩; exact ⟨lowerMat t x, by rfl, rfl⟩
    have hS_disj :
        Set.range (fun x : K => (SL2.points K K).symm (lowerMat t x)) ∩ W ∩ W' = ∅ :=
      Set.eq_empty_of_subset_empty (hdisj' ▸ Set.inter_subset_inter_left W'
        (Set.inter_subset_inter_left W hS_sub))
    rcases (lowerSlice_connected K t).2 W W' hW hW' (hS_sub.trans hcov') hS_disj with h | h
    · exact h ⟨c, rfl⟩
    · exfalso
      have hz : (SL2.points K K).symm (diagInv t) ∈ B ∩ W ∩ W' :=
        ⟨⟨hT_sub ⟨t, rfl⟩, hTW ⟨t, rfl⟩⟩, h ⟨0, rfl⟩⟩
      exact Set.notMem_empty _ (hdisj' ▸ hz)
  rcases hT with hTU | hTV
  · exact Or.inl (extend U V hU hV hcov hdisj hTU)
  · exact Or.inr (extend V U hV hU (by rw [Set.union_comm]; exact hcov)
      (by rw [Set.inter_right_comm]; exact hdisj) hTV)

theorem upperSub_connected [CharP K 2] :
    (SL2.group K).Connected
      (((upperSub K).map (SL2.points K K).symm.toMonoidHom : Set ((SL2.group K).Point K))) := by
  let w : (SL2.group K).Point K := (SL2.points K K).symm (weylW K)
  let c : (SL2.group K).Hom (SL2.group K) := conjugate w
  have hc_pull {Z : Set ((SL2.group K).Point K)} (hZ : (SL2.group K).Closed Z) :
      (SL2.group K).Closed (c.point ⁻¹' Z) := by
    intro g hg
    obtain ⟨u, ⟨n, a, coeff, e⟩, hn, he⟩ := hZ _ hg
    exact ⟨fun x => u (c.point x), ⟨n, fun i => c.pull (a i), coeff, fun x => e (c.point x)⟩,
      hn, fun _ hy => he _ hy⟩
  have hmap (x : (SL2.group K).Point K) :
      c.point x = (SL2.points K K).symm (weylW K * SL2.points K K x * weylW K) := by
    apply (SL2.points K K).injective
    rw [conjugate_at, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply, weylW_inv]
  have himg :
      ((upperSub K).map (SL2.points K K).symm.toMonoidHom : Set ((SL2.group K).Point K)) =
        c.point '' ((lowerSub K).map (SL2.points K K).symm.toMonoidHom : Set ((SL2.group K).Point K)) := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨(SL2.points K K).symm (weylW K * g * weylW K),
        ⟨weylW K * g * weylW K, (weylW_conj_lowerSub g).mpr hg, rfl⟩, ?_⟩
      rw [hmap, MulEquiv.apply_symm_apply]
      change (SL2.points K K).symm (weylW K * (weylW K * g * weylW K) * weylW K) =
        (SL2.points K K).symm g
      exact congrArg _ (weylW_conj_inv g)
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      rw [hmap]
      change (SL2.points K K).symm (weylW K * (SL2.points K K) ((SL2.points K K).symm g) * weylW K) ∈ _
      rw [MulEquiv.apply_symm_apply]
      refine ⟨weylW K * g * weylW K, ?_, rfl⟩
      change weylW K * g * weylW K ∈ upperSub K
      rw [← weylW_conj_lowerSub, weylW_conj_inv]; exact hg
  rw [himg]
  refine ⟨⟨c.point 1, ⟨1, Subgroup.one_mem _, rfl⟩⟩, fun U V hU hV hcov hdisj => ?_⟩
  have h1 := (lowerSub_connected K).2 (c.point ⁻¹' U) (c.point ⁻¹' V) (hc_pull hU) (hc_pull hV)
    (fun x hx => hcov ⟨x, hx, rfl⟩) (by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨⟨hx, hxu⟩, hxv⟩
      have hm : c.point x ∈
          (c.point '' ((lowerSub K).map (SL2.points K K).symm.toMonoidHom : Set ((SL2.group K).Point K)))
            ∩ U ∩ V := ⟨⟨⟨x, hx, rfl⟩, hxu⟩, hxv⟩
      exact Set.notMem_empty _ (hdisj ▸ hm))
  exact h1.imp (fun h => Set.image_subset_iff.mpr h) (fun h => Set.image_subset_iff.mpr h)

omit [IsAlgClosed K] in
/-- Zariski connectedness of a product of connected subsets in `prodGroup G₁ G₂`. -/
theorem prod_connected {A₁ A₂ : Type} [CommRing A₁] [Algebra K A₁] [CommRing A₂] [Algebra K A₂]
    {G₁ : AffineGroup K A₁} {G₂ : AffineGroup K A₂}
    {Z₁ : Set (G₁.Point K)} {Z₂ : Set (G₂.Point K)}
    (h₁ : G₁.Connected Z₁) (h₂ : G₂.Connected Z₂) :
    (prodGroup G₁ G₂).Connected
      ((prodPoints G₁ G₂ K).symm '' (Z₁ ×ˢ Z₂)) := by
  let e := (prodPoints G₁ G₂ K).symm
  have pull_left (y : G₂.Point K) {W : Set ((prodGroup G₁ G₂).Point K)}
      (hW : (prodGroup G₁ G₂).Closed W) : G₁.Closed ((fun x => e (x, y)) ⁻¹' W) := by
    intro x hx
    obtain ⟨u, ⟨n, a, c, he⟩, hn, h0⟩ := hW (e (x, y)) hx
    have hslice (t : A₁ ⊗[K] A₂) : ∃ b : A₁, ∀ x' : G₁.Point K, (e (x', y)).eval t = x'.eval b := by
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ ht₁ ht₂ =>
        obtain ⟨b₁, hb₁⟩ := ht₁
        obtain ⟨b₂, hb₂⟩ := ht₂
        exact ⟨b₁ + b₂, fun x' => by rw [map_add, map_add, hb₁, hb₂]⟩
      | tmul r s =>
        refine ⟨(y.eval s) • r, fun x' => ?_⟩
        rw [prodPoints_symm_eval_tmul, map_smul, smul_eq_mul, mul_comm]
    choose b hb using fun i => hslice (a i)
    exact ⟨fun x' => u (e (x', y)),
      ⟨n, b, c, fun x' => (he (e (x', y))).trans (Finset.sum_congr rfl fun i _ => by rw [hb])⟩,
      hn, fun x' hx' => h0 _ hx'⟩
  have pull_right (x : G₁.Point K) {W : Set ((prodGroup G₁ G₂).Point K)}
      (hW : (prodGroup G₁ G₂).Closed W) : G₂.Closed ((fun y => e (x, y)) ⁻¹' W) := by
    intro y hy
    obtain ⟨u, ⟨n, a, c, he⟩, hn, h0⟩ := hW (e (x, y)) hy
    have hslice (t : A₁ ⊗[K] A₂) : ∃ b : A₂, ∀ y' : G₂.Point K, (e (x, y')).eval t = y'.eval b := by
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ ht₁ ht₂ =>
        obtain ⟨b₁, hb₁⟩ := ht₁
        obtain ⟨b₂, hb₂⟩ := ht₂
        exact ⟨b₁ + b₂, fun y' => by rw [map_add, map_add, hb₁, hb₂]⟩
      | tmul r s =>
        refine ⟨(x.eval r) • s, fun y' => ?_⟩
        rw [prodPoints_symm_eval_tmul, map_smul, smul_eq_mul]
    choose b hb using fun i => hslice (a i)
    exact ⟨fun y' => u (e (x, y')),
      ⟨n, b, c, fun y' => (he (e (x, y'))).trans (Finset.sum_congr rfl fun i _ => by rw [hb])⟩,
      hn, fun y' hy' => h0 _ hy'⟩
  obtain ⟨x₀, hx₀⟩ := h₁.1
  obtain ⟨y₀, hy₀⟩ := h₂.1
  refine ⟨⟨e (x₀, y₀), ⟨(x₀, y₀), ⟨hx₀, hy₀⟩, rfl⟩⟩, fun U V hU hV hcov hdisj => ?_⟩
  have h1 := h₁.2 ((fun x => e (x, y₀)) ⁻¹' U) ((fun x => e (x, y₀)) ⁻¹' V)
    (pull_left y₀ hU) (pull_left y₀ hV)
    (fun x hx => hcov ⟨(x, y₀), ⟨hx, hy₀⟩, rfl⟩)
    (by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨⟨hx, hxu⟩, hxv⟩
      have hm : e (x, y₀) ∈ e '' (Z₁ ×ˢ Z₂) ∩ U ∩ V := ⟨⟨⟨(x, y₀), ⟨hx, hy₀⟩, rfl⟩, hxu⟩, hxv⟩
      exact Set.notMem_empty _ (hdisj ▸ hm))
  have extend (W W' : Set ((prodGroup G₁ G₂).Point K))
      (hW : (prodGroup G₁ G₂).Closed W) (hW' : (prodGroup G₁ G₂).Closed W')
      (hcov' : e '' (Z₁ ×ˢ Z₂) ⊆ W ∪ W') (hdisj' : e '' (Z₁ ×ˢ Z₂) ∩ W ∩ W' = ∅)
      (hZ1 : Z₁ ⊆ (fun x => e (x, y₀)) ⁻¹' W) : e '' (Z₁ ×ˢ Z₂) ⊆ W := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have h2 := h₂.2 ((fun y' => e (x, y')) ⁻¹' W) ((fun y' => e (x, y')) ⁻¹' W')
      (pull_right x hW) (pull_right x hW')
      (fun y' hy' => hcov' ⟨(x, y'), ⟨hx, hy'⟩, rfl⟩)
      (by
        apply Set.eq_empty_of_forall_notMem
        rintro y' ⟨⟨hy', hyW⟩, hyW'⟩
        have hm : e (x, y') ∈ e '' (Z₁ ×ˢ Z₂) ∩ W ∩ W' :=
          ⟨⟨⟨(x, y'), ⟨hx, hy'⟩, rfl⟩, hyW⟩, hyW'⟩
        exact Set.notMem_empty _ (hdisj' ▸ hm))
    rcases h2 with h | h
    · exact h hy
    · exfalso
      have hm : e (x, y₀) ∈ e '' (Z₁ ×ˢ Z₂) ∩ W ∩ W' :=
        ⟨⟨⟨(x, y₀), ⟨hx, hy₀⟩, rfl⟩, hZ1 hx⟩, h hy₀⟩
      exact Set.notMem_empty _ (hdisj' ▸ hm)
  rcases h1 with h1U | h1V
  · exact Or.inl (extend U V hU hV hcov hdisj h1U)
  · exact Or.inr (extend V U hV hU (by rw [Set.union_comm]; exact hcov)
      (by rw [Set.inter_right_comm]; exact hdisj) h1V)

end Connectedness

end
end CharTwo.Coupled
