import CharTwo.BarNervePull

/-!
# The full regular quotient and the derived self-Ext algebra
The comparisons use the actual first kernel. The pullback square
commutes for every morphism of finite type affine group schemes.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first

/-- Restriction of a full regular cycle to the augmentation ideal. -/
abbrev nerveRestrict : G.FirstCocycles →ₐ[K] Bar.cycles K G.Aug :=
  Bar.Nerve.restrict G.aug (functions G.firstGroup)

/-- Normalize a distribution cycle as an actual function. -/
abbrev nerveExtend : Bar.cycles K G.Aug →ₐ[K] G.FirstCocycles :=
  Bar.Nerve.extend G.aug (functions G.firstGroup)

@[simp] theorem nerveRestrict_val (z : G.FirstCocycles) :
    (G.nerveRestrict z).val = distributions G.firstGroup z.val := rfl

@[simp] theorem nerveExtend_val (z : Bar.cycles K G.Aug) :
    (G.nerveExtend z).val = realizeBar G.firstGroup z.val := rfl

def regularBar : G.FirstRegularH ≃ₐ[K] G.H :=
  Bar.Nerve.Regular.cohomology G.firstGroup

def regularExt : G.FirstRegularH ≃ₐ[K] G.FirstExt := G.regularBar.trans G.barExt

theorem regularBar_class (z : G.FirstCocycles) :
    G.regularBar (G.firstClass z) = Bar.cls K G.Aug (G.nerveRestrict z) := rfl

theorem regularExt_class (z : G.FirstCocycles) :
    G.regularExt (G.firstClass z) = G.barExt (Bar.cls K G.Aug (G.nerveRestrict z)) := rfl

theorem regularBar_inverse (z : Bar.cycles K G.Aug) :
    G.regularBar.symm (Bar.cls K G.Aug z) = G.firstClass (G.nerveExtend z) := rfl

theorem regularExt_normalized (z : Bar.cycles K G.Aug) :
    G.regularExt (G.firstClass (G.nerveExtend z)) = G.barExt (Bar.cls K G.Aug z) := by
  rw [regularExt, AlgEquiv.trans_apply, ← regularBar_inverse, AlgEquiv.apply_symm_apply]

theorem regularBar_grade {n : ℕ} {x : G.FirstRegularH} :
    G.regularBar x ∈ G.Hq n ↔ x ∈ G.firstDegree n :=
  Bar.Nerve.Regular.cohomology_grade

theorem regularExt_grade {n : ℕ} {x : G.FirstRegularH} :
    G.regularExt x ∈ G.FirstExtq n ↔ x ∈ G.firstDegree n := by
  rw [regularExt, AlgEquiv.trans_apply, ← G.barExt_degree, ← G.regularBar_grade]
  exact ⟨fun ⟨_,hy,e⟩ => G.barExt.injective e ▸ hy,fun h => ⟨_,h,rfl⟩⟩

theorem firstClass_surjective : Function.Surjective G.firstClass :=
  Bar.Nerve.cls_surjective _ _

theorem firstClass_eq {z w : G.FirstCocycles} : G.firstClass z = G.firstClass w ↔
    ∃ f, G.firstD f = z.val - w.val := Bar.Nerve.Regular.class_eq

theorem firstDegree_iff {n : ℕ} {x : G.FirstRegularH} : x ∈ G.firstDegree n ↔
    ∃ z : G.FirstCocycles, z.val.Homogeneous n ∧ G.firstClass z = x :=
  Bar.Nerve.Regular.mem_grade

theorem firstDegree_map (n : ℕ) :
    (G.firstDegree n).map G.regularExt.toLinearMap = G.FirstExtq n := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact G.regularExt_grade.mpr hy
  · intro h
    obtain ⟨y,rfl⟩ := G.regularExt.surjective x
    exact ⟨_,G.regularExt_grade.mp h,rfl⟩

theorem firstDegree_independent : iSupIndep G.firstDegree := by
  have h := iSupIndep.map_orderIso (Submodule.orderIsoMapComap G.regularBar.symm.toLinearEquiv)
    G.Hq_independent
  have e : (Submodule.orderIsoMapComap G.regularBar.symm.toLinearEquiv) ∘ G.Hq =
      G.firstDegree := by
    funext n
    ext x
    rw [← G.regularBar_grade]
    exact ⟨fun ⟨y,hy,he⟩ => by
      change G.regularBar.symm y = x at he
      rwa [← he, AlgEquiv.apply_symm_apply], fun hx =>
        ⟨_,hx,G.regularBar.symm_apply_apply x⟩⟩
  rwa [e] at h

theorem firstDegree_exhaustive : (⨆ n, G.firstDegree n) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  obtain ⟨N,hN⟩ := Bar.sum_components (G.regularBar x)
  rw [← G.regularBar.symm_apply_apply x, ← hN, map_sum]
  apply Submodule.sum_mem
  intro n _
  apply le_iSup G.firstDegree n
  rw [← regularBar_grade, AlgEquiv.apply_symm_apply]
  exact Bar.component_mem _ _ _ _

/-- Commutativity follows from comparison with the ordinary cup ring
of the first kernel established in the main development. -/
instance firstRegularComm : CommRing G.FirstRegularH where
  __ := (inferInstance : Ring G.FirstRegularH)
  mul_comm x y := G.regularBar.injective (by rw [map_mul, map_mul]; exact mul_comm _ _)

namespace Hom
variable {G} {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {J : AffineGroup K B} (φ : G.Hom J)

theorem regularBar_pull (x : J.FirstRegularH) :
    G.regularBar (φ.pullRegularH x) = φ.pullH (J.regularBar x) :=
  Bar.Nerve.Regular.cohomology_natural φ.first x

theorem regularExt_pull (x : J.FirstRegularH) :
    G.regularExt (φ.pullRegularH x) = φ.pullExt (J.regularExt x) := by
  rw [regularExt, regularExt, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    regularBar_pull, pullExt_barExt]

end Hom

end
end CharTwo.AffineGroup
