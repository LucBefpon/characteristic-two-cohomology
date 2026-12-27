import CharTwo.BarDegree
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Normalized bar cohomology algebra

In characteristic two `d_sq` makes every boundary a cycle. The quotient
uses a two-sided ideal in the generally noncommutative algebra of cycles.
The cohomological grading is an internal direct sum, proved by the
orthogonal projections `component`.
-/

namespace CharTwo.Bar
noncomputable section
variable (K V : Type*) [Field K] [NonUnitalRing V] [Module K V]
    [IsScalarTower K V V] [SMulCommClass K V V]

def cycles : Subalgebra K (Cochain K V) where
  carrier := {z | d K V z = 0}
  zero_mem' := map_zero _
  one_mem' := d_one
  add_mem' := by
    intro f g hf hg
    change d K V (f + g) = 0
    rw [map_add, show d K V f = 0 from hf, show d K V g = 0 from hg, zero_add]
  mul_mem' := by
    intro f g hf hg
    change d K V (f * g) = 0
    rw [d_mul, show d K V f = 0 from hf, show d K V g = 0 from hg,
      zero_mul, mul_zero, zero_add]
  algebraMap_mem' := d_algebraMap

@[simp] theorem mem_cycles {K V : Type*} [Field K] [NonUnitalRing V] [Module K V]
    [IsScalarTower K V V] [SMulCommClass K V V] {f : Cochain K V} :
    f ∈ cycles K V ↔ d K V f = 0 := Iff.rfl

@[simp] theorem d_cycle (z : cycles K V) : d K V z.val = 0 := z.property

def boundaries : Ideal (cycles K V) where
  carrier := {z | ∃ f, d K V f = z.val}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro x y ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, (map_add _ _ _).trans (congrArg₂ (· + ·) hf hg)⟩
  smul_mem' := by
    rintro z x ⟨f, hf⟩
    refine ⟨z.val * f, ?_⟩
    rw [d_mul, d_cycle, zero_mul, zero_add, hf]
    rfl

instance : (boundaries K V).IsTwoSided where
  mul_mem_of_left := by
    rintro x z ⟨f, hf⟩
    refine ⟨f * z.val, ?_⟩
    rw [d_mul, d_cycle, mul_zero, add_zero, hf]
    rfl

/-- The total normalized bar cohomology with the cup product. -/
abbrev H := ↥(cycles K V) ⧸ boundaries K V

def cls : cycles K V →ₐ[K] H K V := Ideal.Quotient.mkₐ K (boundaries K V)

theorem cls_surjective : Function.Surjective (cls K V) :=
  Ideal.Quotient.mkₐ_surjective K (boundaries K V)

/-- Degree `n` classes, defined using homogeneous cycle representatives. -/
def degree (n : ℕ) : Submodule K (H K V) :=
  ((piece K V n).comap (cycles K V).val.toLinearMap).map (cls K V).toLinearMap

section
variable {K V} {p q : ℕ} {x y : H K V}

theorem cls_eq_zero_iff {z : cycles K V} :
    cls K V z = 0 ↔ ∃ f, d K V f = z.val := Ideal.Quotient.eq_zero_iff_mem

theorem cls_eq_iff {z w : cycles K V} :
    cls K V z = cls K V w ↔ ∃ f, d K V f = z.val - w.val := Ideal.Quotient.eq

@[simp] theorem exact_zero [CharP K 2] (f : Cochain K V) :
    cls K V ⟨d K V f, d_sq f⟩ = 0 := cls_eq_zero_iff.mpr ⟨f, rfl⟩

theorem mem_degree : x ∈ degree K V p ↔
    ∃ z : cycles K V, z.val ∈ piece K V p ∧ cls K V z = x := Iff.rfl

theorem one_mem_degree : (1 : H K V) ∈ degree K V 0 :=
  mem_degree.mpr ⟨1, one_mem_piece, map_one _⟩

theorem mul_mem_degree (hx : x ∈ degree K V p) (hy : y ∈ degree K V q) :
    x * y ∈ degree K V (p + q) := by
  obtain ⟨z, hz, rfl⟩ := mem_degree.mp hx
  obtain ⟨w, hw, rfl⟩ := mem_degree.mp hy
  exact mem_degree.mpr ⟨z * w, mul_mem_piece hz hw, map_mul _ _ _⟩

theorem part_cycle (z : cycles K V) (p : ℕ) : part K V p z.val ∈ cycles K V := by
  rw [mem_cycles, d_part, d_cycle, map_zero]

end

def cyclePart (p : ℕ) : cycles K V →ₗ[K] cycles K V where
  toFun z := ⟨part K V p z.val, part_cycle z p⟩
  map_add' z w := Subtype.ext (map_add (part K V p) z.val w.val)
  map_smul' c z := Subtype.ext (map_smul (part K V p) c z.val)

/-- Length projection descends since `d` raises length by one. -/
def component (p : ℕ) : H K V →ₗ[K] H K V :=
  ((boundaries K V).restrictScalars K).liftQ
    ((cls K V).toLinearMap.comp (cyclePart K V p)) <| by
      rintro z ⟨f, hf⟩
      change cls K V (cyclePart K V p z) = 0
      apply cls_eq_zero_iff.mpr
      change ∃ g, d K V g = part K V p z.val
      rw [← hf]
      cases p with
      | zero => exact ⟨0, (map_zero _).trans (part_zero_d f).symm⟩
      | succ p => exact ⟨part K V p f, d_part p f⟩

@[simp] theorem component_cls (p : ℕ) (z : cycles K V) :
    component K V p (cls K V z) = cls K V (cyclePart K V p z) := rfl

theorem component_mem (x : H K V) (p : ℕ) : component K V p x ∈ degree K V p := by
  obtain ⟨z, rfl⟩ := cls_surjective K V x
  exact mem_degree.mpr ⟨cyclePart K V p z, part_mem _ _, rfl⟩

section
variable {K V} {p q : ℕ} {x : H K V}

theorem component_same (hx : x ∈ degree K V p) : component K V p x = x := by
  obtain ⟨z, hz, rfl⟩ := mem_degree.mp hx
  exact congrArg (cls K V) (show cyclePart K V p z = z from Subtype.ext (part_same hz))

theorem component_other (hx : x ∈ degree K V p) (h : q ≠ p) : component K V q x = 0 := by
  obtain ⟨z, hz, rfl⟩ := mem_degree.mp hx
  have he : cyclePart K V q z = 0 := Subtype.ext (part_other hz h)
  rw [component_cls, he, map_zero]

theorem sum_components (x : H K V) :
    ∃ N, ∑ i ∈ Finset.range N, component K V i x = x := by
  obtain ⟨z, rfl⟩ := cls_surjective K V x
  obtain ⟨n, hn⟩ := sum_parts z.val
  refine ⟨n, ?_⟩
  simp only [component_cls, ← map_sum]
  apply congrArg (cls K V)
  apply Subtype.ext
  change ((cycles K V).val (∑ i ∈ Finset.range n, cyclePart K V i z)) = z.val
  rw [map_sum]
  exact hn

end

theorem degree_independent : iSupIndep (degree K V) := by
  rw [iSupIndep_def]
  intro i
  have hle : (⨆ j, ⨆ (_ : j ≠ i), degree K V j) ≤ LinearMap.ker (component K V i) := by
    refine iSup_le fun j => iSup_le fun h x hx => ?_
    exact LinearMap.mem_ker.mpr (component_other hx (Ne.symm h))
  exact Submodule.disjoint_def.mpr fun x hx hx' =>
    (component_same hx).symm.trans (LinearMap.mem_ker.mp (hle hx'))

theorem degree_exhaustive : (⨆ n, degree K V n) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  obtain ⟨n, hn⟩ := sum_components x
  rw [← hn]
  exact Submodule.sum_mem _ fun i _ => (le_iSup (degree K V) i) (component_mem K V x i)

end
end CharTwo.Bar
