import CharTwo.BarNerveReduction

/-!
# An explicit normalization homotopy
Expand every argument as the sum of its augmentation part and its
augmentation-zero part. In each summand repeat the first unit, if any.
This lowers degree and kills every normalized cochain.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open Cochain
open Resolution (V reduced)
variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

def repeatUnit (f : Cochain K A) : List A → K
  | [] => 0
  | x :: l => repeatUnit (shift (reduced ε x).val f) l + ε x * f (1 :: 1 :: l)

theorem repeatUnit_add (f g : Cochain K A) (l : List A) :
    repeatUnit ε (f+g) l = repeatUnit ε f l + repeatUnit ε g l := by
  induction l generalizing f g with
  | nil => simp [repeatUnit]
  | cons x l ih =>
    rw [repeatUnit, repeatUnit, repeatUnit, shift_sum, ih, Cochain.add_apply, mul_add]
    ring

theorem repeatUnit_smul (c : K) (f : Cochain K A) (l : List A) :
    repeatUnit ε (c • f) l = c • repeatUnit ε f l := by
  induction l generalizing f with
  | nil => simp [repeatUnit]
  | cons x l ih =>
    rw [repeatUnit, repeatUnit, shift_scale, ih, Cochain.smul_apply, smul_add, mul_smul_comm]

theorem repeatUnit_multi (f : Cochain K A) : Raw.Multi (repeatUnit ε f) := by
  intro l r
  induction l generalizing f with
  | nil =>
    simp only [List.nil_append, repeatUnit]
    constructor
    · intro x y
      rw [map_add, show ((reduced ε x) + reduced ε y).val =
        (reduced ε x).val + (reduced ε y).val from rfl, shift_add, repeatUnit_add,
        map_add, add_mul]
      ring
    · intro c x
      rw [map_smul, show (c • reduced ε x).val = c • (reduced ε x).val from rfl,
        shift_smul, repeatUnit_smul, map_smul, smul_mul_assoc, smul_add]
  | cons a l ih =>
    simp only [List.cons_append, repeatUnit]
    have h1 := ih (shift (reduced ε a).val f)
    have h2 := f.multi (1 :: 1 :: l) r
    simp only [List.cons_append] at h2
    constructor
    · intro x y
      rw [h1.map_add, h2.map_add, mul_add]
      ring
    · intro c x
      rw [h1.map_smul, h2.map_smul, smul_add, mul_smul_comm]

theorem repeatUnit_zero_of_vanish (f : Cochain K A) (l : List A)
    (h : ∀ t, t.length = l.length + 1 → f t = 0) : repeatUnit ε f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [repeatUnit, ih, h (1 :: 1 :: l) rfl, mul_zero, add_zero]
    exact fun t ht => h _ (by simp only [List.length_cons, ht])

/-- The normalization homotopy of the full bar complex. -/
def hom : Module.End K (Cochain K A) where
  toFun f := ⟨repeatUnit ε f, repeatUnit_multi ε f, by
    obtain ⟨n, hn⟩ := f.bounded
    exact ⟨n, fun l hl => repeatUnit_zero_of_vanish ε f l
      (fun t ht => hn _ (by omega))⟩⟩
  map_add' f g := Cochain.ext (repeatUnit_add ε f g)
  map_smul' c f := Cochain.ext (repeatUnit_smul ε c f)

@[simp] theorem hom_nil (f : Cochain K A) : hom ε f [] = 0 := rfl

theorem hom_cons (f : Cochain K A) (x : A) (l : List A) :
    hom ε f (x :: l) = hom ε (shift (reduced ε x).val f) l + ε x * f (1 :: 1 :: l) :=
  repeatUnit.eq_2 ε f x l

theorem hom_mem {n : ℕ} {f : Cochain K A} (hf : f ∈ piece K A (n+1)) :
    hom ε f ∈ piece K A n := by
  intro l hl
  exact repeatUnit_zero_of_vanish ε f l (fun t ht => mem_piece.mp hf _ (by omega))

theorem hom_mem_zero {f : Cochain K A} (hf : f ∈ piece K A 0) : hom ε f = 0 := by
  ext l
  exact repeatUnit_zero_of_vanish ε f l (fun t ht => mem_piece.mp hf _ (by omega))

theorem shift_hom (x : A) (f : Cochain K A) :
    shift x (hom ε f) =
      hom ε (shift (reduced ε x).val f) + ε x • shift 1 (shift 1 f) :=
  Cochain.ext (hom_cons ε f x)

theorem shift_ideal_hom (x : V ε) (f : Cochain K A) :
    shift x.val (hom ε f) = hom ε (shift x.val f) := by
  rw [shift_hom, reduced_val, show ε x.val = 0 from x.prop, zero_smul, add_zero]

theorem shift_one_hom (f : Cochain K A) : shift 1 (hom ε f) = shift 1 (shift 1 f) := by
  rw [shift_hom, reduced_one, map_one, one_smul]
  change hom ε (shift 0 f) + _ = _
  rw [shift_zero_arg, map_zero, zero_add]

theorem hom_normalized {f : Cochain K A} (h : Normalized f) : hom ε f = 0 := by
  ext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [hom_cons, show f (1 :: 1 :: l) = 0 from h [] (1 :: l), mul_zero, add_zero, ih (h.shift _)]
    rfl

@[simp] theorem hom_inc (f : Cochain K (V ε)) : hom ε (inc ε f) = 0 :=
  hom_normalized ε (inc_normalized ε f)

@[simp] theorem res_hom (f : Cochain K A) : res ε (hom ε f) = 0 := by
  ext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [← shift_apply, shift_res, shift_ideal_hom, ih]
    rfl


end
end CharTwo.Bar.Nerve
