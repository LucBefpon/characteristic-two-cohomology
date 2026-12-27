import Char2AtlasRetractionField

/-!
Cartier divisors with rational local equations. The sheaf of the nth
multiple consists of the local functions z with a^n z regular in a
trivialization with equation a. The equations may have poles.
-/
namespace Char2Atlas
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} {U V : Opens Y}

/-- One equation at each point, locally associated to a common equation. -/
structure CartierData (L : Y → Subalgebra K E) where
  eqn : Y → E
  nz : ∀ y, eqn y ≠ 0
  charts : ∀ y, ∃ (U : Opens Y) (_ : y ∈ U) (a : E), a ≠ 0 ∧
    ∀ x : U, eqn x.val / a ∈ L x.val ∧ a / eqn x.val ∈ L x.val

namespace CartierData
variable (M : CartierData L) (n : ℕ)

def piece : Submodule K E where
  carrier := {z | ∀ y, M.eqn y ^ n * z ∈ L y}
  zero_mem' y := by rw [mul_zero]; exact (L y).zero_mem
  add_mem' {z w} hz hw y := by rw [mul_add]; exact (L y).add_mem (hz y) (hw y)
  smul_mem' k z hz y := by rw [mul_smul_comm]; exact (L y).smul_mem (hz y) k

def sections (U : Opens Y) : Submodule (Sec L U) (U → E) where
  carrier := {f | Admitted (fun y => {z | M.eqn y ^ n * z ∈ L y}) f}
  zero_mem' := ⟨locally_const _, fun x => by
    change M.eqn x.val ^ n * 0 ∈ L x.val
    rw [mul_zero]; exact (L x.val).zero_mem⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.map₂ hg.1 (· + ·), fun x => ?_⟩
    change M.eqn x.val ^ n * (f x + g x) ∈ L x.val
    rw [mul_add]; exact (L x.val).add_mem (hf.2 x) (hg.2 x)
  smul_mem' := by
    intro s f hf
    refine ⟨(sec_locally s).map₂ hf.1 (· * ·), fun x => ?_⟩
    change M.eqn x.val ^ n * (s.val x * f x) ∈ L x.val
    rw [mul_left_comm]
    exact (L x.val).mul_mem (sec_mem s x) (hf.2 x)

abbrev Sections (U : Opens Y) := ↥(M.sections n U)

def res (i : V ≤ U) : M.Sections n U →+ M.Sections n V where
  toFun s := ⟨fun x => s.val (Opens.inclusion i x), s.property.1.restrict i,
    fun x => s.property.2 (Opens.inclusion i x)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem res_comp {W : Opens Y} (i : V ≤ U) (j : W ≤ V) (s : M.Sections n U) :
    M.res n j (M.res n i s) = M.res n (j.trans i) s := rfl

theorem res_smul (i : V ≤ U) (s : M.Sections n U) (a : Sec L U) :
    M.res n i (a • s) = restrict i a • M.res n i s := rfl

theorem sheaf {ι : Type*} (W : ι → Opens Y) (sub : ∀ i, W i ≤ U)
    (cover : ∀ x : U, ∃ i, x.val ∈ W i)
    (s : ∀ i, M.Sections n (W i))
    (agree : ∀ i j, M.res n (inf_le_left : W i ⊓ W j ≤ W i) (s i) = M.res n inf_le_right (s j)) :
    ∃! t : M.Sections n U, ∀ i, M.res n (sub i) t = s i := by
  obtain ⟨f, ⟨hf, he⟩, hu⟩ := glue_values (B := fun y => {z | M.eqn y ^ n * z ∈ L y})
    W sub cover (fun i => (s i).val) (fun i => (s i).property)
    (fun i j x hi hj => congrArg (fun z : M.Sections n (W i ⊓ W j) => z.val ⟨x, hi, hj⟩)
      (agree i j))
  exact ⟨⟨f, hf⟩, fun i => Subtype.ext (funext (he i)), fun v hv => Subtype.ext
    (hu v.val ⟨v.property, fun i x => congrArg (fun z : M.Sections n (W i) => z.val x) (hv i)⟩)⟩

structure Frame (U : Opens Y) (a : E) : Prop where
  nz : a ≠ 0
  unit : ∀ x : U, M.eqn x.val / a ∈ L x.val ∧ a / M.eqn x.val ∈ L x.val

theorem frame_at (y : Y) : ∃ (U : Opens Y) (_ : y ∈ U) (a : E), M.Frame U a := by
  obtain ⟨U, h, a, ha⟩ := M.charts y
  exact ⟨U, h, a, ha.1, ha.2⟩

variable {M n} {a : E}

theorem Frame.iff_mem (h : M.Frame U a) (x : U) (z : E) :
    M.eqn x.val ^ n * z ∈ L x.val ↔ a ^ n * z ∈ L x.val := by
  constructor
  · intro hz
    have hm := (L x.val).mul_mem ((L x.val).pow_mem (h.unit x).2 n) hz
    rwa [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n (M.nz _))] at hm
  · intro hz
    have hm := (L x.val).mul_mem ((L x.val).pow_mem (h.unit x).1 n) hz
    rwa [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n h.nz)] at hm

def Frame.trivialize (h : M.Frame U a) (n : ℕ) : M.Sections n U ≃ₗ[Sec L U] Sec L U where
  toFun f := ⟨fun x => a ^ n * f.val x, f.property.1.map (a ^ n * ·),
    fun x => (h.iff_mem x _).mp (f.property.2 x)⟩
  invFun s := ⟨fun x => s.val x / a ^ n, (sec_locally s).map (· / a ^ n),
    fun x => (h.iff_mem (n := n) x _).mpr (by
      rw [mul_div_cancel₀ _ (pow_ne_zero n h.nz)]
      exact sec_mem s x)⟩
  left_inv f := Subtype.ext (funext fun _ => mul_div_cancel_left₀ _ (pow_ne_zero n h.nz))
  right_inv s := sec_ext fun _ => mul_div_cancel₀ _ (pow_ne_zero n h.nz)
  map_add' _ _ := sec_ext fun _ => mul_add _ _ _
  map_smul' _ _ := sec_ext fun _ => mul_left_comm _ _ _

def asGlobal (M : CartierData L) (n : ℕ) : M.piece n →+ M.Sections n ⊤ where
  toFun z := ⟨fun _ => z.val, locally_const _, fun x => z.property x.val⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def globalEquiv [PreirreducibleSpace Y] (M : CartierData L) (n : ℕ) (y : Y) :
    M.piece n ≃+ M.Sections n ⊤ :=
  AddEquiv.ofBijective (M.asGlobal n) (by
    have he (f : M.Sections n ⊤) (x z : (⊤ : Opens Y)) : f.val x = f.val z := by
      obtain ⟨V, hv, _, h⟩ := f.property.1 x
      obtain ⟨W, hw, _, h'⟩ := f.property.1 z
      obtain ⟨t, ht, ht'⟩ := nonempty_preirreducible_inter V.isOpen W.isOpen ⟨_, hv⟩ ⟨_, hw⟩
      exact (h ⟨t, trivial⟩ ht).symm.trans (h' ⟨t, trivial⟩ ht')
    let p : (⊤ : Opens Y) := ⟨y, trivial⟩
    refine ⟨fun _ _ h => Subtype.ext (congrArg (fun s : M.Sections n ⊤ => s.val p) h), ?_⟩
    intro s
    refine ⟨⟨s.val p, fun x => ?_⟩, Subtype.ext (funext (he s p))⟩
    rw [he s p ⟨x, trivial⟩]
    exact s.property.2 ⟨x, trivial⟩)

end CartierData
end
end Char2Atlas
