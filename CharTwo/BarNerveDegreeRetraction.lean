import CharTwo.BarNerveDegreeProduct

/-!
# Normalization inside individual powers
Every class has a normalized representative in the same degree.
A normalized cycle which bounds already bounds a normalized cochain
of the preceding degree. These statements apply to arbitrary finite
group schemes in characteristic two.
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


theorem distributions_homogeneous {f : Regular G} (h : f.Homogeneous n) :
    distributions G f ∈ piece K (IdealSpace G) n := by
  obtain ⟨z,rfl⟩ := (functions G).surjective f
  rw [distributions_eq, AlgEquiv.symm_apply_apply]
  exact res_mem _ ((functions_homogeneous z n).mp h)

def projection (G : AffineGroup K A) (n : ℕ) : Module.End K (Power K A n) :=
  (project G n).comp ((realizeBar G).toLinearMap.comp
    ((distributions G).toLinearMap.comp (incl G n)))

theorem incl_projection (a : Power K A n) :
    incl G n (projection G n a) = realizeBar G (distributions G (incl G n a)) := by
  simp only [projection, LinearMap.comp_apply, AlgHom.toLinearMap_apply, project_eq]
  exact incl_coeff ((realizeBar_homogeneous _ _).mpr
    (distributions_homogeneous (incl_degree a)))

theorem projection_fixed (a : Power K A n) : projection G n a = a ↔ a ∈ normalized G n := by
  rw [← (incl_injective G n).eq_iff, incl_projection, realize_distributions_iff, mem_normalized]

theorem projection_normal (a : Power K A n) : projection G n a ∈ normalized G n :=
  show incl G n (projection G n a) ∈ normal G from ⟨_,(incl_projection a).symm⟩

theorem projection_blocks (a : Power K A n) (b : Power K A m) :
    projection G (n+m) (blocks G a b) = blocks G (projection G n a) (projection G m b) := by
  apply incl_injective G (n+m)
  simp only [incl_projection, incl_blocks, map_mul]

theorem projection_pull {B : Type} [CommRing B] [Algebra K B] [Module.Finite K B]
    {J : AffineGroup K B} (φ : G.Hom J) (a : Power K B n) :
    projection G n (pullPower φ n a) = pullPower φ n (projection J n a) := by
  apply incl_injective G n
  rw [incl_projection, incl_pullPower, incl_pullPower, incl_projection,
    distributions_pullback, pullback_realize]

variable [CharP K 2]

theorem projection_d (a : Power K A n) :
    projection G (n+1) (coboundary G n a) = coboundary G n (projection G n a) := by
  apply incl_injective G (n+1)
  rw [incl_projection, incl_coboundary, incl_coboundary, incl_projection,
    distributions_d, realizeBar_d]

def projectClosed (z : closed G n) : closed G n :=
  ⟨projection G n z.val, LinearMap.mem_ker.mpr (by
    rw [← projection_d, show coboundary G n z.val = 0 from z.prop, map_zero])⟩

theorem class_projection (z : closed G n) :
    classMap G n z = classMap G n (projectClosed z) := by
  rw [classMap_eq, exactSpace_iff]
  refine ⟨regularHom G (incl G n z.val),?_⟩
  have h := regularNormalization (incl G n z.val)
  rw [incl_closed, map_zero, add_zero] at h
  change _ = incl G n (z.val - projection G n z.val)
  rw [map_sub, incl_projection]
  exact h.symm

theorem normalized_onto (x : PowerH G n) :
    ∃ z : closed G n, z.val ∈ normalized G n ∧ classMap G n z = x := by
  obtain ⟨z,rfl⟩ := classMap_surjective G n x
  exact ⟨projectClosed z,projection_normal z.val,(class_projection z).symm⟩

theorem normalized_exact {z : closed G (n+1)} (h : z.val ∈ normalized G (n+1)) :
    z ∈ exactSpace G (n+1) ↔ ∃ a : normalized G n, coboundary G n a.val = z.val := by
  rw [exactSpace_succ]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨⟨_,projection_normal a⟩,?_⟩
    change coboundary G n (projection G n a) = _
    rw [← projection_d, ha, (projection_fixed _).mpr h]
  · exact fun ⟨a,ha⟩ => ⟨a.val,ha⟩

theorem normalized_eq {z w : closed G (n+1)} (hz : z.val ∈ normalized G (n+1))
    (hw : w.val ∈ normalized G (n+1)) :
    classMap G (n+1) z = classMap G (n+1) w ↔
      ∃ a : normalized G n, coboundary G n a.val = z.val - w.val := by
  rw [classMap_eq]
  exact normalized_exact (z := z-w) ((normalized G (n+1)).sub_mem hz hw)

end Degree

end
end CharTwo.Bar.Nerve
