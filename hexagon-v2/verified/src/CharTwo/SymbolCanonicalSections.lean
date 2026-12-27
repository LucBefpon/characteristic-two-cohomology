import CharTwo.SymbolCanonicalLine

/-!
# The direct sum of the graded duals of local cohomology

A section is a finitely supported dependent family. Its ambient
component in degree j is the dual of local cohomology in degree −j.
Multiplication by a homogeneous generator gives a linear equivalence
from the entire original algebra to this direct sum.
-/
namespace CharTwo.Canonical
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {U : IndexedAlgebra K R ℤ} {D : ℕ} {p : ℤ}

def sections (U : IndexedAlgebra K R ℤ) (D : ℕ) :
    Submodule K (∀ j : ℤ, Omega U D j) where
  carrier := {x | ∃ T : Finset ℤ, ∀ j ∉ T, x j = 0}
  zero_mem' := ⟨∅,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨S,hS⟩ ⟨T,hT⟩
    refine ⟨S ∪ T,fun j hj => ?_⟩
    rw [Pi.add_apply,hS j (fun h => hj (Finset.mem_union_left _ h)),
      hT j (fun h => hj (Finset.mem_union_right _ h)),add_zero]
  smul_mem' := by
    rintro c x ⟨S,hS⟩
    exact ⟨S,fun j hj => by rw [Pi.smul_apply,hS j hj,smul_zero]⟩

def sectionEval (U : IndexedAlgebra K R ℤ) (D : ℕ) (j : ℤ) :
    sections U D →ₗ[K] Omega U D j where
  toFun x := x.val j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Generates
variable {w : Omega U D p} (hw : Generates w) (L : Internal U)

def equivTo (hw : Generates w) (i j : ℤ) (h : i+p = j) : U.space i ≃ₗ[K] Omega U D j :=
  h ▸ hw.equiv i

theorem equivTo_apply (hw : Generates w) (i j : ℤ) (h : i+p = j) (a : U.space i) :
    hw.equivTo i j h a = omegaMulTo a h w := by
  subst j
  rfl

def toSections (hw : Generates w) (L : Internal U) : R →ₗ[K] sections U D where
  toFun x := ⟨fun j => hw.equivTo (j-p) j (sub_add_cancel _ _) (L.projection (j-p) x),by
    refine ⟨(L.indices x).image (· + p), fun j hj => ?_⟩
    have h : j-p ∉ L.indices x := fun h => hj (Finset.mem_image.mpr ⟨j-p,h,sub_add_cancel _ _⟩)
    dsimp only; rw [L.absent h,map_zero]⟩
  map_add' x y := Subtype.ext (funext fun j =>
    map_add ((hw.equivTo (j-p) j (sub_add_cancel _ _)).toLinearMap.comp
      (L.projection (j-p))) x y)
  map_smul' c x := Subtype.ext (funext fun j =>
    map_smul ((hw.equivTo (j-p) j (sub_add_cancel _ _)).toLinearMap.comp
      (L.projection (j-p))) c x)

theorem component_to (x : R) (i j : ℤ) (h : i+p = j) :
    (hw.toSections L x).val j = hw.equivTo i j h (L.projection i x) := by
  have he : i = j-p := by omega
  subst i
  rfl

theorem component (x : R) (i : ℤ) :
    (hw.toSections L x).val (i+p) = hw.equiv i (L.projection i x) :=
  hw.component_to L x i (i+p) rfl

theorem sections_injective : Function.Injective (hw.toSections L) := by
  intro x y he
  let z := x-y
  have hz : hw.toSections L z = 0 := by rw [show z = x-y from rfl,map_sub,he,sub_self]
  have eq (i : ℤ) : L.proj i z = 0 := by
    have h := hw.component L z i
    rw [hz] at h
    have ht : L.projection i z = 0 := (hw.equiv i).injective (h.symm.trans (map_zero _).symm)
    exact congrArg Subtype.val ht
  obtain ⟨T,hT⟩ := L.decompose z
  exact sub_eq_zero.mp (hT.symm.trans (Finset.sum_eq_zero fun i _ => eq i))

theorem sections_surjective : Function.Surjective (hw.toSections L) := by
  intro z
  obtain ⟨T,hT⟩ := z.property
  let y (j : ℤ) := (hw.equivTo (j-p) j (sub_add_cancel _ _)).symm (z.val j)
  let x := ∑ j ∈ T, (y j).val
  have coeff (j : ℤ) : L.projection (j-p) x = y j := by
    apply Subtype.ext
    change L.proj (j-p) (∑ i ∈ T, (y i).val) = (y j).val
    rw [map_sum]
    by_cases hj : j ∈ T
    · rw [Finset.sum_eq_single_of_mem j hj]
      · exact L.fixed (y j).property
      intro k _ hkj
      rw [L.on_pure (y k).property,ite_eq_right (by omega)]
    rw [Finset.sum_eq_zero]
    · have hy : y j = 0 := by dsimp only [y]; rw [hT j hj,map_zero]
      exact congrArg Subtype.val hy.symm
    intro k hk
    rw [L.on_pure (y k).property,ite_eq_right (by intro h; exact hj ((show k = j by omega) ▸ hk))]
  refine ⟨x,Subtype.ext (funext fun j => ?_)⟩
  rw [hw.component_to L x (j-p) j (sub_add_cancel _ _),coeff]
  exact LinearEquiv.apply_symm_apply _ _

def sectionsEquiv (hw : Generates w) (L : Internal U) : R ≃ₗ[K] sections U D :=
  LinearEquiv.ofBijective (hw.toSections L) ⟨hw.sections_injective L,hw.sections_surjective L⟩

theorem sectionsEquiv_component (x : R) (i : ℤ) :
    (hw.sectionsEquiv L x).val (i+p) = omegaMul (L.projection i x) w :=
  hw.component L x i

end Generates
end
end CharTwo.Canonical
