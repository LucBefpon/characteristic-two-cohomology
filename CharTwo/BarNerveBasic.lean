import CharTwo.Bar
import CharTwo.BarBasis
import CharTwo.BarContract

/-!
# Full and normalized bar cochains
The full complex uses the entire augmented algebra, with the two extra
faces contributed by its augmentation. Restriction to the kernel and
extension using the augmentation splitting preserve concatenation.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open Cochain
open Resolution (V reduced)
variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

section Linear
variable {U W : Type} [NonUnitalRing U] [Module K U] [NonUnitalRing W] [Module K W]
  (F : U →ₗ[K] W)

theorem multi_pre {f : List W → K} (hf : Raw.Multi f) :
    Raw.Multi (fun l : List U => f (l.map F)) := by
  intro l r
  simp only [List.map_append, List.map_cons]
  constructor
  · intro x y
    rw [map_add]
    exact (hf _ _).map_add _ _
  · intro c x
    rw [map_smul]
    exact (hf _ _).map_smul _ _

theorem cup_pre (f g : List W → K) (l : List U) :
    Raw.cup f g (l.map F) =
      Raw.cup (fun r => f (r.map F)) (fun r => g (r.map F)) l := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, Raw.cup_cons, Raw.cup_cons, ih]
    rfl

/-- Pullback on the graded algebra needs only a linear map. -/
def pre : Cochain K W →ₐ[K] Cochain K U where
  toFun f := ⟨fun l => f (l.map F), multi_pre F f.multi, by
    obtain ⟨n, hn⟩ := f.bounded
    exact ⟨n, fun l hl => hn (l.map F) (by simpa using hl)⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' f g := Cochain.ext (cup_pre F f.val g.val)
  map_one' := by
    ext l
    cases l <;> rfl
  commutes' c := by
    ext l
    cases l <;> rfl

@[simp] theorem pre_apply (f : Cochain K W) (l : List U) :
    pre F f l = f (l.map F) := rfl

theorem pre_mem {f : Cochain K W} {p : ℕ}
    (hf : f ∈ piece K W p) : pre F f ∈ piece K U p :=
  fun l hl => mem_piece.mp hf (l.map F) (by simpa using hl)

@[simp] theorem shift_zero_arg (f : Cochain K U) : shift 0 f = 0 :=
  Cochain.ext (fun l => map_zero (slot f [] l))

@[simp] theorem shift_zero_cochain (x : U) : shift x (0 : Cochain K U) = 0 := rfl

theorem shift_sum (x : U) (f g : Cochain K U) :
    shift x (f + g) = shift x f + shift x g := rfl

theorem shift_scale (x : U) (c : K) (f : Cochain K U) :
    shift x (c • f) = c • shift x f := rfl

end Linear

def inclusion : V ε →ₙₐ[K] A where
  toFun := Subtype.val
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extension by projecting every argument to the augmentation ideal. -/
def inc : Cochain K (V ε) →ₐ[K] Cochain K A := pre (reduced ε)

/-- Restriction to the augmentation ideal. -/
def res : Cochain K A →ₐ[K] Cochain K (V ε) := cochainMap (inclusion ε)

@[simp] theorem inc_apply (f : Cochain K (V ε)) (l : List A) :
    inc ε f l = f (l.map (reduced ε)) := rfl

@[simp] theorem res_apply (f : Cochain K A) (l : List (V ε)) :
    res ε f l = f (l.map Subtype.val) := rfl

theorem inc_mem {f : Cochain K (V ε)} {n : ℕ} (hf : f ∈ piece K (V ε) n) :
    inc ε f ∈ piece K A n := pre_mem _ hf

theorem res_mem {f : Cochain K A} {n : ℕ} (hf : f ∈ piece K A n) :
    res ε f ∈ piece K (V ε) n := cochainMap_mem _ hf

@[simp] theorem reduced_one : reduced ε 1 = 0 := by
  apply Subtype.ext
  simp [Resolution.reduced_val]

@[simp] theorem reduced_val (u : V ε) : reduced ε u.val = u := by
  apply Subtype.ext
  rw [Resolution.reduced_val, show ε u.val = 0 from u.prop, map_zero, sub_zero]

@[simp] theorem res_inc (f : Cochain K (V ε)) : res ε (inc ε f) = f := by
  ext l
  rw [res_apply, inc_apply, List.map_map, show (reduced ε) ∘ Subtype.val = @id (V ε)
    from funext (reduced_val ε), List.map_id]

theorem inc_injective : Function.Injective (inc ε) :=
  Function.LeftInverse.injective (g := res ε) (res_inc ε)

theorem shift_inc (x : A) (f : Cochain K (V ε)) :
    shift x (inc ε f) = inc ε (shift (reduced ε x) f) := rfl

theorem shift_res (x : V ε) (f : Cochain K A) :
    shift x (res ε f) = res ε (shift x.val f) := rfl

@[simp] theorem shift_one_inc (f : Cochain K (V ε)) : shift 1 (inc ε f) = 0 := by
  rw [shift_inc, reduced_one, shift_zero_arg, map_zero]

/-- Vanishing whenever a unit is inserted. -/
def Normalized (f : Cochain K A) : Prop := ∀ l r, f (l ++ 1 :: r) = 0

theorem inc_normalized (f : Cochain K (V ε)) : Normalized (inc ε f) := by
  intro l r
  rw [inc_apply, List.map_append, List.map_cons, reduced_one]
  exact map_zero (slot f _ _)

theorem Normalized.shift {f : Cochain K A} (h : Normalized f) (x : A) :
    Normalized (Cochain.shift x f) := fun l r => h (x :: l) r

theorem split_shift (x : A) (f : Cochain K A) :
    shift x f = shift (reduced ε x).val f + ε x • shift 1 f := by
  rw [← shift_smul, ← shift_add, Resolution.reduced_val,
    ← Algebra.algebraMap_eq_smul_one, sub_add_cancel]

theorem inc_res_iff (f : Cochain K A) : inc ε (res ε f) = f ↔ Normalized f := by
  constructor
  · intro h
    simpa only [h] using inc_normalized ε (res ε f)
  · intro h
    ext l
    induction l generalizing f with
    | nil => rfl
    | cons x l ih =>
      have hs : shift x f = shift (reduced ε x).val f := by
        rw [split_shift ε x, show shift 1 f = 0 from Cochain.ext (h []), smul_zero, add_zero]
      change shift x (inc ε (res ε f)) l = shift x f l
      rw [shift_inc, shift_res, ← hs, ih _ (h.shift x)]

theorem mem_inc_range (f : Cochain K A) : f ∈ (inc ε).range ↔ Normalized f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact inc_normalized _ _
  · exact fun h => ⟨res ε f, (inc_res_iff ε f).mpr h⟩

def normalizedEquiv : Cochain K (V ε) ≃ₐ[K] (inc ε).range :=
  AlgEquiv.ofInjective (inc ε) (inc_injective ε)

end
end CharTwo.Bar.Nerve
