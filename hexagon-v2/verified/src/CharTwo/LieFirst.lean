import CharTwo.InvariantOperators
import CharTwo.GroupCohomology
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Primitive distributions and the Lie algebra

The inclusion of the first kernel induces an isomorphism on tangent
spaces. We construct the inclusion of the Lie algebra in the augmentation
ideal of the distribution algebra and prove stability under squaring and
brackets. This gives the primitive generators for bar cochains.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  (G : AffineGroup K A)

theorem tangent_kills_first (v : G.lie) {x : A} (h : x ∈ G.firstIdeal) :
    v.val.lin x = 0 := by
  change x ∈ Submodule.span A ((fun x : A => x ^ 2) '' (G.m : Set A)) at h
  have hv := (mem_lie _).mp v.property
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    change v.val.lin (a ^ 2) = 0
    rw [pow_two, hv, show G.ε a = 0 from ha, zero_mul, zero_add]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, zero_add]
  | smul a x hx h =>
    rw [smul_eq_mul, hv, h, show G.ε x = 0 from G.firstIdeal_le hx, mul_zero, zero_mul, zero_add]

variable [CharP K 2]

theorem firstTangent_bijective : Function.Bijective G.firstInclusion.tangent := by
  constructor
  · intro v w h
    apply Subtype.ext
    apply Dual.ext
    intro x
    obtain ⟨a, rfl⟩ := G.π_surjective x
    exact congrArg (fun u : G.lie => u.val.lin a) h
  · intro v
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective G.π.toLinearMap
      (LinearMap.range_eq_top.mpr G.π_surjective)
    let w := Dual.ofLin G.firstGroup (v.val.lin.comp s)
    have hw : ∀ a, w.lin (G.π a) = v.val.lin a := by
      intro a
      apply sub_eq_zero.mp
      change v.val.lin (s (G.π a)) - v.val.lin a = 0
      rw [← map_sub]
      apply G.tangent_kills_first v
      rw [← G.π_eq_zero, map_sub]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hs (G.π a))
    have hw' : w ∈ G.firstGroup.lie := by
      intro a b
      obtain ⟨x, rfl⟩ := G.π_surjective a
      obtain ⟨y, rfl⟩ := G.π_surjective b
      rw [← map_mul, hw, hw, hw, G.firstGroup_ε, G.firstGroup_ε]
      exact v.property x y
    exact ⟨⟨w, hw'⟩, Subtype.ext (Dual.ext hw)⟩

/-- The tangent isomorphism induced by the closed immersion of the first kernel. -/
def firstTangent : G.firstGroup.lie ≃ₗ[K] G.lie :=
  LinearEquiv.ofBijective G.firstInclusion.tangent G.firstTangent_bijective

@[simp] theorem firstTangent_apply (u : G.firstGroup.lie) (x : A) :
    (G.firstTangent u).val.lin x = u.val.lin (G.π x) := rfl

@[simp] theorem firstTangent_symm_π (u : G.lie) (x : A) :
    (G.firstTangent.symm u).val.lin (G.π x) = u.val.lin x := by
  rw [← G.firstTangent_apply, G.firstTangent.apply_symm_apply]

theorem finite_lie [Algebra.FiniteType K A] : Module.Finite K G.lie := by
  let := G.finite_dist
  exact Module.Finite.of_surjective G.firstTangent.toLinearMap G.firstTangent.surjective

/-- Primitive element of the augmentation ideal associated to a tangent vector. -/
def generator : G.lie →ₗ[K] G.Aug where
  toFun x := ⟨(G.firstTangent.symm x).val,
    ((mem_lie _).mp (G.firstTangent.symm x).property).one⟩
  map_add' x y := Subtype.ext (congrArg (fun u : G.firstGroup.lie => u.val) (map_add G.firstTangent.symm x y))
  map_smul' c x := Subtype.ext (congrArg (fun u : G.firstGroup.lie => u.val) (map_smul G.firstTangent.symm c x))

@[simp] theorem generator_π (x : G.lie) (a : A) :
    (G.generator x).val.lin (G.π a) = x.val.lin a := G.firstTangent_symm_π x a

theorem generator_injective : Function.Injective G.generator :=
  fun _ _ h => G.firstTangent.symm.injective (Subtype.ext (congrArg (fun u : G.Aug => u.val) h))

theorem generator_range (v : G.Aug) :
    v ∈ LinearMap.range G.generator ↔ v.val.Primitive := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (G.firstTangent.symm x).property
  · intro hv
    let x : G.firstGroup.lie := ⟨v.val, hv⟩
    exact ⟨G.firstTangent x, Subtype.ext (congrArg (fun u : G.firstGroup.lie => u.val) (G.firstTangent.symm_apply_apply x))⟩

theorem generator_square (v : G.lie) :
    G.generator v * G.generator v ∈ LinearMap.range G.generator :=
  (G.generator_range _).mpr (lie_square (G.firstTangent.symm v).property)

theorem generator_bracket (v w : G.lie) :
    G.generator v * G.generator w + G.generator w * G.generator v ∈ LinearMap.range G.generator :=
  (G.generator_range _).mpr (lie_bracket (G.firstTangent.symm v).property
    (G.firstTangent.symm w).property)

namespace Hom
variable {G} {H : AffineGroup K B}

def augMap (f : G.Hom H) : G.Aug →ₙₐ[K] H.Aug :=
  Bar.augmentationMap f.first.dual f.first.dual_aug

@[simp] theorem augMap_generator (f : G.Hom H) (v : G.lie) :
    f.augMap (G.generator v) = H.generator (f.tangent v) := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  obtain ⟨b, rfl⟩ := H.π_surjective a
  change (f.first.dual (G.generator v).val).lin (H.π b) = _
  rw [dual_lin, first_pull_π, generator_π, generator_π, tangent_apply]

end Hom
end
end CharTwo.AffineGroup
