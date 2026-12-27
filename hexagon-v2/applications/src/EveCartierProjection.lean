import PhaseTwo.KernelFixedWeight
import Mathlib.LinearAlgebra.Projection

/-!
# Weight-zero projection for the full kernel of a central isogeny

The complement is spanned by eigenspaces detected by nontrivial scalars
over test algebras. Ground-field points alone would lose infinitesimal
central kernels. The complement is stable under translations and under
multiplication by invariants.
-/
noncomputable section
namespace EveCartier.Central
open CharTwo CharTwo.AffineGroup PhaseTwo.KernelExact
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 180000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D]
    {H : AffineGroup K A} {G : AffineGroup K B}
    {π : H.Hom G} (X : H.AlgebraAction R)

private def evalTest (g : H.Point D) : R →ₐ[K] D ⊗[K] R :=
  X.point includeRight (Point.extend includeLeft g)

private theorem evalTest_apply (g : H.Point D) (x : R) :
    evalTest X g x = X.rep.onTest D g (1 ⊗ₜ[K] x) := by
  have h := X.extension_detect (AlgHom.id K D) g ((1:D) ⊗ₜ[K] x)
  rw [productMap_apply_tmul,map_one,one_mul,TensorProduct.map_tmul] at h
  exact h

def eigen (g : H.Point D) (a : D) : Submodule K R :=
  LinearMap.ker ((evalTest X g).toLinearMap - TensorProduct.mk K D R a)

theorem eigen_iff (g : H.Point D) (a : D) (x : R) :
    x ∈ eigen X g a ↔ X.rep.onTest D g (1 ⊗ₜ[K] x) = a ⊗ₜ[K] x := by
  rw [eigen,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,← evalTest_apply]
  rfl

def moving (π : H.Hom G) (X : H.AlgebraAction R) : Submodule K R :=
  Submodule.span K {x | ∃ (D : Type) (_ : CommRing D) (_ : Algebra K D)
    (g : H.Point D) (a : D), π.point g = 1 ∧ a ≠ 1 ∧ x ∈ eigen X g a}

theorem eigen_stable (hπ : CentralIsogeny π) {g : H.Point D} (hg : π.point g = 1)
    (a : D) (u : H.Point K) (x : R) (hx : x ∈ eigen X g a) :
    X.rep.onPoints u x ∈ eigen X g a := by
  rw [eigen_iff] at hx ⊢
  have he := Subgroup.mem_center_iff.mp (hπ.central D g hg) (base D u)
  rw [← Representation.onTest_base,← mul_apply_eq_comp,← map_mul,← he,
    map_mul,mul_apply_eq_comp,hx,Representation.onTest_base]

theorem eigen_mul {g : H.Point D} (hg : π.point g = 1) (a : D)
    {r : R} (hr : r ∈ π.kernelFixed X) (x : R) (hx : x ∈ eigen X g a) :
    r*x ∈ eigen X g a := by
  have he := (test_fixed π X r).mp hr D g hg
  rw [eigen_iff] at hx ⊢
  rw [← evalTest_apply] at hx he ⊢
  rw [map_mul,he,hx,tmul_mul_tmul,one_mul]

theorem eigen_disjoint {g : H.Point D} (hg : π.point g = 1) {a : D} (ha : a ≠ 1)
    {x : R} (hx : x ∈ eigen X g a) (hm : x ∈ π.kernelFixed X) : x = 0 := by
  by_contra hn
  have h := ((eigen_iff X g a x).mp hx).symm.trans ((test_fixed π X x).mp hm D g hg)
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one K hn
  have he := congrArg (Bar.FiniteGroup.slice p) h
  rw [Bar.FiniteGroup.slice_simple,Bar.FiniteGroup.slice_simple,hp,one_smul,one_smul] at he
  exact ha he

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : H.Reductive) (hπ : CentralIsogeny π) {F : H.Flag} (d : F.Data)

include red hπ in
theorem weight_moving {a : F.P} {x : R} (hx : x ∈ d.weight X.rep a)
    (hn : x ∉ π.kernelFixed X) : x ∈ moving π X := by
  rw [test_fixed] at hn
  push Not at hn
  obtain ⟨D,_,_,g,hg,he⟩ := hn
  obtain ⟨t,rfl⟩ := PhaseTwo.Rep.centralizer_torus red F.maximal (x := g)
    (fun _ => (Subgroup.mem_center_iff.mp (hπ.central D g hg) _).symm)
  rw [← d.schemeWeight_eq] at hx
  have ht := hx D t
  exact Submodule.subset_span ⟨D,_,_,_,_,hg,fun e => he (ht.trans (by rw [e])),
    (eigen_iff _ _ _ _).mpr ht⟩

include red hπ d in
theorem complementary : IsCompl (π.kernelFixed X).toSubmodule (moving π X) := by
  let w := d.split X.rep
  refine ⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr (top_unique ?_)⟩
  · intro x hx hm
    apply w.zero_of_proj
    intro i
    by_contra hn
    have hf : w.proj i x ∈ π.kernelFixed X :=
      w.proj_mem (S := (π.kernelFixed X).toSubmodule) (fun g _ => stable π X g) hx i
    have hl : moving π X ≤ LinearMap.ker (w.proj i) := by
      apply Submodule.span_le.mpr
      rintro y ⟨D,_,_,g,a,hg,ha,hy⟩
      exact eigen_disjoint X hg ha (w.proj_mem (S := eigen X g a)
        (fun u _ => eigen_stable X hπ hg a u) hy i)
        (transfer red hπ d (w.weight_proj i x) hn hf (w.weight_proj i y))
    exact hn (hl hm)
  intro x _
  rw [← w.sum_proj x]
  apply Submodule.sum_mem
  intro i _
  by_cases h : w.proj i x ∈ π.kernelFixed X
  · exact Submodule.mem_sup_left h
  exact Submodule.mem_sup_right (weight_moving X red hπ d (w.weight_proj i x) h)

/-- The uniquely determined projection to kernel weight zero. -/
def project (red : H.Reductive) (hπ : CentralIsogeny π) (d : F.Data) : R →ₗ[K] R :=
  (π.kernelFixed X).toSubmodule.projection _ (complementary X red hπ d)

theorem project_mem (x : R) : project X red hπ d x ∈ π.kernelFixed X :=
  Submodule.projection_apply_mem (complementary X red hπ d) x

theorem project_fixed {x : R} (hx : x ∈ π.kernelFixed X) : project X red hπ d x = x :=
  Submodule.projection_apply_of_mem_left (complementary X red hπ d) hx

theorem project_zero {x : R} (hx : x ∈ moving π X) : project X red hπ d x = 0 :=
  Submodule.projection_apply_of_mem_right (complementary X red hπ d) hx

private theorem commute (L : R →ₗ[K] R) (hl : ∀ x ∈ π.kernelFixed X, L x ∈ π.kernelFixed X)
    (he : ∀ (D : Type) [CommRing D] [Algebra K D] (g : H.Point D), π.point g = 1 →
      ∀ (a : D) (x : R), x ∈ eigen X g a → L x ∈ eigen X g a)
    (x : R) : project X red hπ d (L x) = L (project X red hπ d x) := by
  have hm : moving π X ≤ (moving π X).comap L := by
    apply Submodule.span_le.mpr
    rintro y ⟨D,_,_,g,a,hg,ha,hy⟩
    exact Submodule.subset_span ⟨D,_,_,g,a,hg,ha,he D g hg a y hy⟩
  have hx : x ∈ (π.kernelFixed X).toSubmodule ⊔ moving π X := by
    rw [(complementary X red hπ d).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,map_add,project_fixed _ _ _ _ (hl y hy),
    project_zero _ _ _ _ (show L z ∈ moving π X from hm hz),
    map_add,project_fixed _ _ _ _ hy,project_zero _ _ _ _ hz,add_zero,add_zero]

theorem project_act (u : H.Point K) (x : R) :
    project X red hπ d (X.act u x) = X.act u (project X red hπ d x) := by
  rw [← X.act_rep,← X.act_rep]
  exact commute X red hπ d (X.rep.onPoints u) (stable π X u)
    (fun _ _ _ _ hg a => eigen_stable X hπ hg a u) x

theorem project_mul {r : R} (hr : r ∈ π.kernelFixed X) (x : R) :
    project X red hπ d (r*x) = r*project X red hπ d x :=
  commute X red hπ d (LinearMap.mul K R r) (fun _ hy => Subalgebra.mul_mem _ hr hy)
    (fun _ _ _ _ hg a => eigen_mul X hg a hr) x

theorem project_unique (P : R →ₗ[K] R) (hf : ∀ x ∈ π.kernelFixed X, P x = x)
    (hz : ∀ x ∈ moving π X, P x = 0) : P = project X red hπ d := by
  ext x
  have hx : x ∈ (π.kernelFixed X).toSubmodule ⊔ moving π X := by
    rw [(complementary X red hπ d).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨y,hy,z,hz',rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,map_add,hf y hy,hz z hz',project_fixed _ _ _ _ hy,project_zero _ _ _ _ hz']

#print axioms complementary
#print axioms project_unique
#print axioms project_act
#print axioms project_mul
end EveCartier.Central
end
