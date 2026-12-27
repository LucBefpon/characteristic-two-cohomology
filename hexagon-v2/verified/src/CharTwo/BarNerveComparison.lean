import CharTwo.BarNerveFaces

/-!
# Regular functions and the normalized distribution complex
All statements here concern finite affine group schemes. In particular
their test algebras need not be fields or reduced rings.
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

abbrev IdealSpace (G : AffineGroup K A) := Resolution.V (Dual.augmentation G)
abbrev BarSpace (G : AffineGroup K A) := Cochain K (IdealSpace G)

/-- A normalized distribution cochain as a function on powers. -/
def realizeBar (G : AffineGroup K A) : BarSpace G →ₐ[K] Regular G :=
  (functions G).toAlgHom.comp (inc (Dual.augmentation G))

theorem realizeBar_eq (f : BarSpace G) :
    realizeBar G f = functions G (inc (Dual.augmentation G) f) := rfl

/-- The explicit inverse on normalized functions and a retraction on
all regular cochains. -/
def distributions (G : AffineGroup K A) : Regular G →ₐ[K] BarSpace G :=
  (res (Dual.augmentation G)).comp (functions G).symm.toAlgHom

theorem distributions_eq (f : Regular G) :
    distributions G f = res (Dual.augmentation G) ((functions G).symm f) := rfl

@[simp] theorem distributions_realize (f : BarSpace G) :
    distributions G (realizeBar G f) = f := by
  rw [distributions_eq, realizeBar_eq, AlgEquiv.symm_apply_apply, res_inc]

theorem realize_distributions_iff (f : Regular G) :
    realizeBar G (distributions G f) = f ↔ f.Normalized := by
  obtain ⟨f,rfl⟩ := (functions G).surjective f
  rw [distributions_eq, realizeBar_eq, AlgEquiv.symm_apply_apply,
    (functions G).injective.eq_iff, inc_res_iff, functions_normalized]

theorem realizeBar_injective (G : AffineGroup K A) : Function.Injective (realizeBar G) :=
  Function.LeftInverse.injective (g := distributions G) distributions_realize

/-- The subalgebra characterized by unit insertions on test algebras. -/
def normal (G : AffineGroup K A) : Subalgebra K (Regular G) := (realizeBar G).range

theorem mem_normal_iff (f : Regular G) : f ∈ normal G ↔ f.Normalized := by
  rw [← realize_distributions_iff]
  constructor
  · rintro ⟨g,rfl⟩
    exact congrArg (realizeBar G) (distributions_realize g)
  · exact fun h => ⟨_,h⟩

/-- Isomorphism of normalized graded cochain algebras. -/
def normalizedFunctions (G : AffineGroup K A) : BarSpace G ≃ₐ[K] normal G :=
  AlgEquiv.ofInjective (realizeBar G) (realizeBar_injective G)

@[simp] theorem normalizedFunctions_val (f : BarSpace G) :
    (normalizedFunctions G f).val = realizeBar G f := rfl

theorem normalizedFunctions_symm (f : normal G) :
    (normalizedFunctions G).symm f = distributions G f.val := by
  apply realizeBar_injective G
  rw [(realize_distributions_iff _).mpr ((mem_normal_iff _).mp f.prop),
    ← normalizedFunctions_val, AlgEquiv.apply_symm_apply]

theorem realizeBar_homogeneous (f : BarSpace G) (n : ℕ) :
    (realizeBar G f).Homogeneous n ↔ f ∈ piece K (IdealSpace G) n := by
  rw [realizeBar_eq, functions_homogeneous]
  exact ⟨fun h => by simpa only [res_inc] using res_mem (Dual.augmentation G) h, inc_mem _⟩

theorem realizeBar_cup {p : ℕ} {f : BarSpace G} (hf : f ∈ piece K (IdealSpace G) p)
    (g : BarSpace G) (l r : List (G.Point R)) (hl : l.length = p) :
    (realizeBar G (f*g)).eval (l++r) = (realizeBar G f).eval l * (realizeBar G g).eval r := by
  rw [map_mul]
  exact Regular.eval_cup_append ((realizeBar_homogeneous _ _).mpr hf) _ _ _ hl

theorem distributions_d (f : Regular G) :
    distributions G (Regular.d G f) = d K (IdealSpace G) (distributions G f) := by
  rw [distributions_eq, Regular.d, differential_apply, AlgEquiv.symm_apply_apply,
    res_delta, distributions_eq]

variable [CharP K 2]

theorem realizeBar_d (f : BarSpace G) :
    realizeBar G (d K (IdealSpace G) f) = Regular.d G (realizeBar G f) := by
  rw [realizeBar_eq, realizeBar_eq, inc_d, Regular.d, differential_e]

theorem realizeBar_faces (f : BarSpace G) (l : List (G.Point R)) :
    (realizeBar G (d K (IdealSpace G) f)).eval l = faces (realizeBar G f).eval l := by
  rw [realizeBar_d, Regular.eval_d]

def normalD (G : AffineGroup K A) : Module.End K (normal G) :=
  ((Regular.d G).comp (normal G).val.toLinearMap).codRestrict (normal G).toSubmodule
    (fun f => (mem_normal_iff _).mpr (Regular.d_normalized ((mem_normal_iff _).mp f.prop)))

theorem normalizedFunctions_d (f : BarSpace G) :
    normalizedFunctions G (d K (IdealSpace G) f) = normalD G (normalizedFunctions G f) :=
  Subtype.ext (realizeBar_d f)

/-- Deformation retraction onto the pointwise normalized functions. -/
def regularHom (G : AffineGroup K A) : Module.End K (Regular G) :=
  (functions G).toLinearMap.comp ((hom (Dual.augmentation G)).comp
    (functions G).symm.toLinearMap)

omit [CharP K 2] in
theorem regularHom_functions (f : Cochain K G.Dual) :
    regularHom G (functions G f) = functions G (hom (Dual.augmentation G) f) := by
  change functions G (hom _ ((functions G).symm _)) = _
  rw [AlgEquiv.symm_apply_apply]

theorem regularNormalization (f : Regular G) :
    f - realizeBar G (distributions G f) =
      Regular.d G (regularHom G f) + regularHom G (Regular.d G f) := by
  obtain ⟨z,rfl⟩ := (functions G).surjective f
  rw [distributions_eq, AlgEquiv.symm_apply_apply, realizeBar_eq, regularHom_functions,
    Regular.d, differential_e, differential_e, regularHom_functions, ← map_add,
    ← map_sub, normalization]

namespace Regular

/-- Cycles and the quotient by the two-sided ideal of full coboundaries. -/
abbrev Cycles (G : AffineGroup K A) := cycles (Dual.augmentation G) (functions G)
abbrev H (G : AffineGroup K A) := Cohom (Dual.augmentation G) (functions G)
abbrev classOf (G : AffineGroup K A) := cls (Dual.augmentation G) (functions G)
abbrev grade (G : AffineGroup K A) := degree (Dual.augmentation G) (functions G)

theorem class_eq {z w : Cycles G} : classOf G z = classOf G w ↔
    ∃ f, d G f = z.val - w.val := cls_eq _ _

theorem mem_grade {n : ℕ} {x : H G} :
    x ∈ grade G n ↔ ∃ z : Cycles G, z.val.Homogeneous n ∧ classOf G z = x := by
  rw [grade, mem_degree]
  refine exists_congr (fun z => and_congr ?_ Iff.rfl)
  rw [← functions_homogeneous, AlgEquiv.apply_symm_apply]

/-- The full regular cohomology algebra is the normalized distribution
bar cohomology algebra. -/
def cohomology (G : AffineGroup K A) : H G ≃ₐ[K] Bar.H K (IdealSpace G) :=
  comparison (Dual.augmentation G) (functions G)

theorem cohomology_grade {n : ℕ} {x : H G} :
    cohomology G x ∈ Bar.degree K (IdealSpace G) n ↔ x ∈ grade G n :=
  comparison_degree _ _

theorem cohomology_class (z : Cycles G) :
    cohomology G (classOf G z) =
      Bar.cls K (IdealSpace G) ⟨distributions G z.val, (restrict _ _ z).prop⟩ := rfl

theorem cohomology_inverse (z : Bar.cycles K (IdealSpace G)) :
    (cohomology G).symm (Bar.cls K (IdealSpace G) z) =
      classOf G ⟨realizeBar G z.val, (extend (Dual.augmentation G) (functions G) z).prop⟩ := rfl

end Regular

end
end CharTwo.Bar.Nerve
