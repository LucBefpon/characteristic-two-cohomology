import CharTwo.BarAdjacent
import CharTwo.Bar

/-!
# The final slot of a normalized cochain

The right end of a word gives the additional face in the injective
bar resolution of a trivial left module.
-/
namespace CharTwo.Bar
noncomputable section
variable {K V : Type} [Field K] [NonUnitalRing V] [Module K V]

namespace Cochain

/-- Fix the final argument. -/
def lastSlot (x : V) (f : Cochain K V) : Cochain K V :=
  ⟨fun l => f (l ++ [x]), by
    constructor
    · intro l r
      simp only [List.append_assoc, List.cons_append]
      exact f.multi _ _
    · obtain ⟨n, hn⟩ := f.bounded
      exact ⟨n, fun l hl => hn _ (by simp; omega)⟩⟩

@[simp] theorem lastSlot_apply (x : V) (f : Cochain K V) (l : List V) :
    lastSlot x f l = f (l ++ [x]) := rfl

theorem lastSlot_add (x y : V) (f : Cochain K V) :
    lastSlot (x + y) f = lastSlot x f + lastSlot y f :=
  ext fun l => (f.multi l []).map_add x y

theorem lastSlot_smul (a : K) (x : V) (f : Cochain K V) :
    lastSlot (a • x) f = a • lastSlot x f :=
  ext fun l => (f.multi l []).map_smul a x

theorem lastSlot_mem {p : ℕ} {f : Cochain K V} (hf : f ∈ piece K V (p+1)) (x : V) :
    lastSlot x f ∈ piece K V p := fun l hl => mem_piece.mp hf _ (by simpa using hl)

theorem lastSlot_of_zero {f : Cochain K V} (hf : f ∈ piece K V 0) (x : V) :
    lastSlot x f = 0 := ext fun l => mem_piece.mp hf _ (by simp)

/-- If the right factor has zero constant term, fixing the last
argument acts only on the right factor. -/
theorem lastSlot_mul (x : V) (f g : Cochain K V) (hg : g [] = 0) :
    lastSlot x (f * g) = f * lastSlot x g := by
  ext l
  induction l generalizing f with
  | nil =>
    rw [lastSlot_apply, List.nil_append, mul_cons, mul_nil, mul_nil, lastSlot_apply,
      List.nil_append, hg, mul_zero, add_zero]
  | cons y l ih =>
    rw [lastSlot_apply, List.cons_append, mul_cons, mul_cons, lastSlot_apply, List.cons_append]
    exact congrArg (_ + ·) (ih (shift y f))

theorem ext_last {f g : Cochain K V} (h0 : f [] = g [])
    (h : ∀ x, lastSlot x f = lastSlot x g) : f = g := by
  apply ext
  intro l
  induction l using List.reverseRecOn with
  | nil => exact h0
  | append_singleton l x _ => exact congrArg (fun z : Cochain K V => z l) (h x)

end Cochain

open Cochain
variable [IsScalarTower K V V] [SMulCommClass K V V]

@[simp] theorem d_single (f : Cochain K V) (x : V) : d K V f [x] = 0 := by
  rw [d_cons, d_nil, Raw.prepend_nil, zero_add]

theorem d_append_two (f : Cochain K V) (l : List V) (y x : V) :
    d K V f ((l ++ [y]) ++ [x]) =
      d K V (lastSlot x f) (l ++ [y]) + f (l ++ [y * x]) := by
  rw [List.append_assoc, List.cons_append, List.nil_append, d_apply, Raw.d_at_cut]
  have h : Raw.d (fun r => f ((l ++ [y]) ++ r)) [x] = 0 := by
    rw [Raw.d_cons, Raw.d_nil, Raw.prepend_nil, zero_add]
  rw [h, add_zero]
  rfl

end
end CharTwo.Bar
