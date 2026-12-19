import CharTwo.BarNerveDegree

/-!
# The normalized subspace inside a single power
The unit-insertion tests use exactly n arguments. Each homogeneous
component of the normalized distribution bar algebra is identified
with this subspace, compatibly with differential and cup product.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
open Cochain
variable [Module.Finite K A]

namespace Degree
open Regular
variable {n m : ℕ}

def normalized (G : AffineGroup K A) (n : ℕ) : Submodule K (Power K A n) :=
  (normal G).toSubmodule.comap (incl G n)

theorem mem_normalized {a : Power K A n} :
    a ∈ normalized G n ↔ (incl G n a).Normalized := mem_normal_iff _

theorem normalized_iff {a : Power K A n} :
    a ∈ normalized G n ↔ ∀ {R : Type} [CommRing R] [Algebra K R]
      (l r : List (G.Point R)) (h : (l ++ 1 :: r).length = n), atTuple (l ++ 1 :: r) h a = 0 := by
  rw [mem_normalized]
  constructor
  · intro ha R _ _ l r h
    rw [← eval_incl]
    exact ha l r
  · intro ha R _ _ l r
    by_cases h : (l ++ 1 :: r).length = n
    · rw [eval_incl _ _ h, ha]
    exact (homogeneous_iff _ _).mp (incl_degree a) _ h

theorem normalized_zero : normalized G 0 = ⊤ := by
  apply top_unique
  intro a _
  rw [normalized_iff]
  intro R _ _ l r h
  simp at h

def fromBar (G : AffineGroup K A) (n : ℕ) :
    piece K (IdealSpace G) n →ₗ[K] Power K A n :=
  (project G n).comp ((realizeBar G).toLinearMap.comp (piece K (IdealSpace G) n).subtype)

theorem fromBar_eq (f : piece K (IdealSpace G) n) :
    fromBar G n f = (realizeBar G f.val).coeff n :=
  project_eq _ _

theorem incl_fromBar (f : piece K (IdealSpace G) n) :
    incl G n (fromBar G n f) = realizeBar G f.val := by
  rw [fromBar_eq]
  exact incl_coeff ((realizeBar_homogeneous _ _).mpr f.prop)

theorem fromBar_injective (G : AffineGroup K A) (n : ℕ) :
    Function.Injective (fromBar G n) := by
  intro x y h
  apply Subtype.ext
  apply realizeBar_injective G
  rw [← incl_fromBar, ← incl_fromBar, h]

theorem range_fromBar (G : AffineGroup K A) (n : ℕ) :
    LinearMap.range (fromBar G n) = normalized G n := by
  ext a
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨f,rfl⟩
    change incl G n (fromBar G n f) ∈ normal G
    exact ⟨_,(incl_fromBar f).symm⟩
  · intro ha
    obtain ⟨f,hf⟩ := show incl G n a ∈ normal G from ha
    change realizeBar G f = incl G n a at hf
    have hh : f ∈ piece K (IdealSpace G) n := by
      rw [← realizeBar_homogeneous, hf]
      exact incl_degree _
    refine ⟨⟨f,hh⟩,?_⟩
    apply incl_injective G n
    exact (incl_fromBar _).trans hf

def normalEquiv (G : AffineGroup K A) (n : ℕ) :
    piece K (IdealSpace G) n ≃ₗ[K] normalized G n :=
  (LinearEquiv.ofInjective _ (fromBar_injective G n)).trans
    (LinearEquiv.ofEq _ _ (range_fromBar G n))

theorem normalEquiv_apply (f : piece K (IdealSpace G) n) :
    (normalEquiv G n f).val = fromBar G n f := rfl

theorem normalEquiv_inverse (a : normalized G n) :
    ((normalEquiv G n).symm a).val = distributions G (incl G n a.val) := by
  obtain ⟨f,rfl⟩ := (normalEquiv G n).surjective a
  rw [LinearEquiv.symm_apply_apply, normalEquiv_apply, incl_fromBar, distributions_realize]

theorem normalEquiv_blocks (f : piece K (IdealSpace G) n) (g : piece K (IdealSpace G) m) :
    (normalEquiv G (n+m) ⟨f.val * g.val, mul_mem_piece f.prop g.prop⟩).val =
      blocks G (normalEquiv G n f).val (normalEquiv G m g).val := by
  apply incl_injective G (n+m)
  simp only [normalEquiv_apply, incl_fromBar, incl_blocks, map_mul]

variable [CharP K 2]

theorem normalEquiv_coboundary (f : piece K (IdealSpace G) n) :
    (normalEquiv G (n+1) ⟨Bar.d K (IdealSpace G) f.val, d_mem_piece f.prop⟩).val =
      coboundary G n (normalEquiv G n f).val := by
  apply incl_injective G (n+1)
  simp only [normalEquiv_apply, incl_fromBar, incl_coboundary, realizeBar_d]

end Degree

end
end CharTwo.Bar.Nerve
