import Char2AtlasCartierData

/-!
From ordinary transition functions on any open cover to rational equations.
This removes the need to supply an embedding of a line bundle into E.
-/
namespace Char2Atlas
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} {B : Subalgebra K E}

/-- Coordinates of a section satisfy s_i = g_ij s_j. The inverse of g_ij
is g_ji by the two identities on the overlaps. -/
structure LineBundleCover (L : Y → Subalgebra K E) (ι : Type) where
  U : ι → Opens Y
  cover : ∀ y, ∃ i, y ∈ U i
  g : ∀ i j, Sec L (U i ⊓ U j)
  one : ∀ i y (h : y ∈ U i), (g i i).val ⟨y, h, h⟩ = 1
  cocycle : ∀ i j k y (hi : y ∈ U i) (hj : y ∈ U j) (hk : y ∈ U k),
    (g i j).val ⟨y, hi, hj⟩ * (g j k).val ⟨y, hj, hk⟩ = (g i k).val ⟨y, hi, hk⟩

namespace LineBundleCover
variable (D : LineBundleCover L ι)

theorem nonzero (i j : ι) (y : Y) (hi : y ∈ D.U i) (hj : y ∈ D.U j) :
    (D.g i j).val ⟨y, hi, hj⟩ ≠ 0 := by
  have h := D.cocycle i j i y hi hj hi
  rw [D.one i y hi] at h
  exact left_ne_zero_of_mul (h.trans_ne one_ne_zero)

def Ratios (a : ι → E) : Prop :=
  ∀ i j y (hi : y ∈ D.U i) (hj : y ∈ D.U j), a i / a j = (D.g i j).val ⟨y, hi, hj⟩

theorem ratios [PreirreducibleSpace Y] (c : Affine L B) :
    ∃ a : ι → E, (∀ i, a i ≠ 0) ∧ D.Ratios a := by
  classical
  let η := c.pt ⊥
  obtain ⟨k, hk⟩ := D.cover η
  let a := fun i => if hi : η ∈ D.U i then (D.g i k).val ⟨η, hi, hk⟩ else 1
  have ha (i : ι) : a i ≠ 0 := by
    unfold a
    split
    · rename_i hi
      exact D.nonzero i k η hi hk
    · exact one_ne_zero
  refine ⟨a, ha, ?_⟩
  intro i j y hi hj
  have hi' : η ∈ D.U i := c.generic_in ⟨_, hi⟩
  have hj' : η ∈ D.U j := c.generic_in ⟨_, hj⟩
  apply (div_eq_iff (ha j)).mpr
  rw [constant_field (D.g i j) _ ⟨η, hi', hj'⟩]
  simp only [a, dite_eq_left hi', dite_eq_left hj']
  exact (D.cocycle i j k η hi' hj' hk).symm

structure Presentation (M : CartierData L) (a : ι → E) : Prop where
  frame : ∀ i, M.Frame (D.U i) (a i)
  ratios : D.Ratios a

theorem present [PreirreducibleSpace Y] (c : Affine L B) :
    ∃ (M : CartierData L) (a : ι → E), D.Presentation M a := by
  obtain ⟨a, ha, h⟩ := D.ratios c
  choose ind hi using D.cover
  let f := fun y => a (ind y)
  have hu (i : ι) (x : D.U i) :
      f x.val / a i ∈ L x.val ∧ a i / f x.val ∈ L x.val := by
    unfold f
    rw [h _ _ _ (hi _) x.property, h _ _ _ x.property (hi _)]
    exact ⟨sec_mem (D.g (ind x.val) i) ⟨_, hi _, x.property⟩,
      sec_mem (D.g i (ind x.val)) ⟨_, x.property, hi _⟩⟩
  let M : CartierData L := ⟨f, fun y => ha (ind y),
    fun y => ⟨D.U (ind y), hi y, _, ha _, hu (ind y)⟩⟩
  exact ⟨M, a, fun i => ⟨ha i, hu i⟩, h⟩

/-- Global sections given by the usual matching equations in the nth tensor power. -/
def matching (n : ℕ) : Submodule K (∀ i, Sec L (D.U i)) where
  carrier := {s | ∀ i j y (hi : y ∈ D.U i) (hj : y ∈ D.U j),
    (s i).val ⟨y, hi⟩ = (D.g i j).val ⟨y, hi, hj⟩ ^ n * (s j).val ⟨y, hj⟩}
  zero_mem' i j y hi hj := (mul_zero _).symm
  add_mem' := by
    intro s t hs ht i j y hi hj
    exact (congrArg₂ (· + ·) (hs i j y hi hj) (ht i j y hi hj)).trans (mul_add _ _ _).symm
  smul_mem' := by
    intro k s hs i j y hi hj
    exact (congrArg (k • ·) (hs i j y hi hj)).trans (mul_smul_comm _ _ _).symm

end LineBundleCover
end
end Char2Atlas
