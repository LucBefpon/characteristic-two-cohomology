import CharTwo.BarCoinduced
import CharTwo.BarLastSlot
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The terms of the injective resolution

The total coinduced module is a direct sum in nonnegative degrees.
Finite dimensionality of the augmented algebra guarantees a common
length bound for all values of a coinduced vector.
-/
namespace CharTwo.Bar.Resolution
noncomputable section

variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

abbrev V := ↥(augmentationIdeal ε)
abbrev C := Cochain K (V ε)
abbrev I := Coind K A (C ε)

/-- The homogeneous coinduced vectors of resolution degree `n`. -/
def term (n : ℕ) : Submodule A (I ε) where
  carrier := {x | ∀ a : A, x a ∈ piece K (V ε) n}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun hx hy a => (piece K _ n).add_mem (hx a) (hy a)
  smul_mem' := fun b _ hx a => hx (a * b)

theorem mem_term {x : I ε} {n : ℕ} : x ∈ term ε n ↔ ∀ a : A, x a ∈ piece K (V ε) n := Iff.rfl

def proj (n : ℕ) : Module.End A (I ε) := Coind.post A (part K (V ε) n)

@[simp] theorem proj_apply (n : ℕ) (x : I ε) (a : A) :
    proj ε n x a = part K (V ε) n (x a) := rfl

theorem proj_mem (n : ℕ) (x : I ε) : proj ε n x ∈ term ε n := fun _ => part_mem _ _

theorem proj_eq {n : ℕ} {x : I ε} (hx : x ∈ term ε n) : proj ε n x = x :=
  Coind.ext (fun a => part_same (mem_term ε |>.mp hx a))

theorem proj_ne {n m : ℕ} {x : I ε} (hx : x ∈ term ε n) (h : m ≠ n) :
    proj ε m x = 0 := Coind.ext (fun a => part_other (mem_term ε |>.mp hx a) h)

/-- Each resolution term is an injective left module over the original
algebra. This is the extension property, with no field-linear splitting
assumed in the statement. -/
theorem term_injective (n : ℕ) : IsInjectiveModule A (term ε n) :=
  IsInjectiveModule.retract (Coind.injective K A (C ε)) (term ε n).subtype
    ((proj ε n).codRestrict (term ε n) (proj_mem ε n))
    (fun x => Subtype.ext (proj_eq ε x.property))

theorem term_independent : iSupIndep (term ε) := by
  rw [iSupIndep_def]
  intro i
  have hle : (⨆ j, ⨆ (_ : j ≠ i), term ε j) ≤ LinearMap.ker (proj ε i) := by
    refine iSup_le fun j => iSup_le fun h x hx => ?_
    exact LinearMap.mem_ker.mpr (proj_ne ε hx (Ne.symm h))
  exact Submodule.disjoint_def.mpr fun x hx hx' =>
    (proj_eq ε hx).symm.trans (LinearMap.mem_ker.mp (hle hx'))

/-- Bound on all cochain lengths of a coinduced vector. -/
def AtMost (x : I ε) (n : ℕ) : Prop := ∀ a : A, Raw.Bound (x a).val n

theorem term_atMost {n : ℕ} {x : I ε} (hx : x ∈ term ε n) : AtMost ε x n :=
  fun a l hl => mem_piece.mp (mem_term ε |>.mp hx a) l (ne_of_gt hl)

theorem atMost_mono {n m : ℕ} {x : I ε} (hx : AtMost ε x n) (h : n ≤ m) :
    AtMost ε x m := fun a => (hx a).mono h

theorem atMost_act {x : I ε} {n : ℕ} (hx : AtMost ε x n) (a : A) :
    AtMost ε (a • x) n := fun b => hx (b * a)

theorem atMost_add {n : ℕ} {x y : I ε} (hx : AtMost ε x n) (hy : AtMost ε y n) :
    AtMost ε (x + y) n := by
  intro a l hl
  exact (Cochain.add_apply (x a) (y a) l).trans (by rw [hx a l hl, hy a l hl, zero_add])

theorem sum_proj {n : ℕ} {x : I ε} (hx : AtMost ε x n) :
    ∑ i ∈ Finset.range (n + 1), proj ε i x = x := by
  apply Coind.ext
  intro a
  let L : I ε →ₗ[K] C ε := {
    toFun y := y a
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  change L (∑ i ∈ Finset.range (n+1), proj ε i x) = x a
  rw [map_sum]
  exact sum_parts_of_bound (hx a)

variable [Module.Finite K A]

theorem bounded (x : I ε) : ∃ n, AtMost ε x n := by
  let b := Module.finBasis K A
  have h (i : Fin (Module.finrank K A)) := (x (b i)).bounded
  choose N hN using h
  refine ⟨Finset.univ.sup N, ?_⟩
  intro a l hl
  rw [← b.sum_repr a, map_sum, Bar.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_smul, Cochain.smul_apply, show x.lin (b i) l = 0 from
    hN i l (lt_of_le_of_lt (Finset.le_sup hi) hl), smul_zero]

theorem term_exhaustive : (⨆ n, term ε n) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  obtain ⟨n, hn⟩ := bounded ε x
  rw [← sum_proj ε hn]
  exact Submodule.sum_mem _ fun i _ => (le_iSup (term ε) i) (proj_mem ε i x)

end
end CharTwo.Bar.Resolution
