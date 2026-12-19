import CharTwo.BarNerveDegreeClasses

/-!
# Operations on the ordinary quotients of single powers
The product and restriction are characterized on all representatives.
The blocks multiply without permutations and each restriction replaces
each argument by its image under the group morphism.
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

variable {B : Type} [CommRing B] [Algebra K B] [Module.Finite K B] {J : AffineGroup K B}
  (φ : G.Hom J)

def pullPower (n : ℕ) : Power K B n →ₐ[K] Power K A n :=
  let p := AlgHom.id K (Power K A n)
  atTuple ((tuple G n p).map φ.point) ((List.length_map _).trans (tuple_length _ p))

theorem pullPower_coeff (f : Regular J) (n : ℕ) :
    pullPower φ n (f.coeff n) = (pullback φ f).coeff n := by
  rw [← eval_generic (pullback φ f), eval_pullback, eval_tuple f _
    ((List.length_map _).trans (tuple_length n _))]
  rfl

theorem incl_pullPower (a : Power K B n) :
    incl G n (pullPower φ n a) = pullback φ (incl J n a) := by
  have h := pullPower_coeff φ (incl J n a) n
  rw [incl_same] at h
  rw [h]
  exact incl_coeff (pullback_degree φ (incl_degree a))

theorem eval_pullPower (a : Power K B n) (l : List (G.Point R)) (h : l.length = n) :
    atTuple l h (pullPower φ n a) = atTuple (l.map φ.point) ((List.length_map _).trans h) a := by
  rw [← eval_incl, incl_pullPower, eval_pullback, eval_incl _ _ ((List.length_map _).trans h)]

theorem pullPower_d (a : Power K B n) :
    pullPower φ (n+1) (coboundary J n a) = coboundary G n (pullPower φ n a) := by
  apply incl_injective G (n+1)
  rw [incl_pullPower, incl_coboundary, pullback_d, incl_coboundary, incl_pullPower]

theorem pullPower_blocks (a : Power K B n) (b : Power K B m) :
    pullPower φ (n+m) (blocks J a b) = blocks G (pullPower φ n a) (pullPower φ m b) := by
  apply incl_injective G (n+m)
  rw [incl_pullPower, incl_blocks, map_mul, incl_blocks, incl_pullPower, incl_pullPower]

def pullClosed (z : closed J n) : closed G n :=
  ⟨pullPower φ n z.val, LinearMap.mem_ker.mpr (by
    rw [← pullPower_d, show coboundary J n z.val = 0 from z.prop, map_zero])⟩

variable [CharP K 2]

def total (G : AffineGroup K A) (n : ℕ) : PowerH G n →ₗ[K] Regular.H G :=
  (grade G n).subtype.comp (gradeEquiv G n).toLinearMap

theorem total_injective (G : AffineGroup K A) (n : ℕ) : Function.Injective (total G n) :=
  Subtype.val_injective.comp (gradeEquiv G n).injective

theorem total_class (z : closed G n) : total G n (classMap G n z) = classOf G (cycle G n z) :=
  gradeEquiv_class z

theorem total_mem (x : PowerH G n) : total G n x ∈ grade G n := (gradeEquiv G n x).prop

theorem total_onto {x : Regular.H G} : x ∈ grade G n ↔ ∃ y, total G n y = x :=
  ⟨fun h => ⟨(gradeEquiv G n).symm ⟨x,h⟩,
    congrArg Subtype.val ((gradeEquiv G n).apply_symm_apply _)⟩,
    fun ⟨y,e⟩ => e ▸ total_mem y⟩

def closedBlocks (z : closed G n) (w : closed G m) : closed G (n+m) :=
  ⟨blocks G z.val w.val, closed_iff.mpr (by
    rw [incl_blocks, Regular.d, differential_mul]
    change Regular.d G _ * _ + _ * Regular.d G _ = _
    rw [incl_closed, incl_closed, zero_mul, mul_zero, add_zero])⟩

theorem cycle_blocks (z : closed G n) (w : closed G m) :
    cycle G (n+m) (closedBlocks z w) = cycle G n z * cycle G m w :=
  Subtype.ext (incl_blocks _ _)

theorem total_mul_mem (x : PowerH G n) (y : PowerH G m) :
    total G n x * total G m y ∈ grade G (n+m) := by
  obtain ⟨z,rfl⟩ := classMap_surjective G n x
  obtain ⟨w,rfl⟩ := classMap_surjective G m y
  rw [total_class, total_class, ← map_mul, ← cycle_blocks, ← total_class]
  exact total_mem _

def cupClasses (x : PowerH G n) (y : PowerH G m) : PowerH G (n+m) :=
  (gradeEquiv G (n+m)).symm ⟨_,total_mul_mem x y⟩

theorem total_cup (x : PowerH G n) (y : PowerH G m) :
    total G (n+m) (cupClasses x y) = total G n x * total G m y :=
  congrArg Subtype.val ((gradeEquiv G (n+m)).apply_symm_apply _)

theorem cupClasses_class (z : closed G n) (w : closed G m) :
    cupClasses (classMap G n z) (classMap G m w) = classMap G (n+m) (closedBlocks z w) := by
  apply total_injective G (n+m)
  rw [total_cup, total_class, total_class, total_class, cycle_blocks, map_mul]

def pullClasses (x : PowerH J n) : PowerH G n :=
  (gradeEquiv G n).symm ⟨_,restriction_degree φ (total_mem x)⟩

theorem total_pull (x : PowerH J n) :
    total G n (pullClasses φ x) = restriction φ (total J n x) :=
  congrArg Subtype.val ((gradeEquiv G n).apply_symm_apply _)

theorem pullClasses_class (z : closed J n) :
    pullClasses φ (classMap J n z) = classMap G n (pullClosed φ z) := by
  apply total_injective G n
  rw [total_pull, total_class, total_class, restriction_class]
  exact congrArg (classOf G) (Subtype.ext (incl_pullPower φ z.val).symm)

theorem pullClasses_cup (x : PowerH J n) (y : PowerH J m) :
    pullClasses φ (cupClasses x y) = cupClasses (pullClasses φ x) (pullClasses φ y) := by
  apply total_injective G (n+m)
  rw [total_cup, total_pull, total_cup, total_pull, total_pull, map_mul]

end Degree

end
end CharTwo.Bar.Nerve
