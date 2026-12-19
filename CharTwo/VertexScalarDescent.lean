import CharTwo.VertexScalarInjective
import CharTwo.VertexGorensteinEquiv
import CharTwo.TheoremA
import CharTwo.InvariantNormal
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Descent of the ring assertions of Theorem A

No separability is needed. The linear projection of the larger
field onto the smaller one, normalized at 1, produces a module
retraction of scalar extension. This preserves cancellation of
denominators. Restriction and the direct summand argument descend
the same bound on the self-injective dimension.
-/

noncomputable section
namespace CharTwo

open scoped TensorProduct
set_option autoImplicit false

variable {K R L S : Type} [Field K] [CommRing R] [Algebra K R] [Field L] [Algebra K L]
    [CommRing S] [Algebra L S]

namespace Vertex.ScalarRestriction

def project (R : Type) [CommRing R] [Algebra K R] (f : Module.Dual K L) :
    R ⊗[K] L →ₗ[R] R :=
  LinearMap.liftBaseChange R ((Algebra.linearMap K R).comp f)

theorem project_tmul (f : Module.Dual K L) (x : R) (c : L) :
    project R f (x ⊗ₜ[K] c) = f c • x := by
  rw [project,LinearMap.liftBaseChange_tmul,LinearMap.comp_apply,Algebra.linearMap_apply,
    smul_eq_mul,mul_comm,Algebra.smul_def]

theorem project_one {f : Module.Dual K L} (hf : f 1 = 1) (x : R) :
    project R f (x ⊗ₜ[K] (1:L)) = x := by rw [project_tmul,hf,one_smul]

theorem include_injective (K L R : Type) [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] :
    Function.Injective (Algebra.TensorProduct.includeLeft : R →ₐ[K] R ⊗[K] L) := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  exact (show Function.LeftInverse (project R f) Algebra.TensorProduct.includeLeft
    from project_one hf).injective

theorem normal (K L R : Type) [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [IsDomain (R ⊗[K] L)] [IsIntegrallyClosed (R ⊗[K] L)] : IsIntegrallyClosed R := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  let i : R →ₐ[K] R ⊗[K] L := Algebra.TensorProduct.includeLeft
  have hi := include_injective K L R
  apply normal_of_cancel i hi
  rintro a b hb ⟨x,hx⟩
  have he : b • a = i x := by
    rw [Algebra.smul_def,Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,
      mul_comm]
    exact hx.symm
  have hp : b * project R f a = x := by
    change b • project R f a = x
    rw [← map_smul,he]
    exact project_one hf _
  refine ⟨project R f a,mul_left_cancel₀ ((map_ne_zero_iff i hi).mpr hb) ?_⟩
  change i x = a * i b at hx
  change i b * i (project R f a) = _
  rw [← map_mul,hp,hx,mul_comm]

theorem self_dimension {n : ℕ} (h : InjDimLE (R ⊗[K] L) n (R ⊗[K] L)) : InjDimLE R n R := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  exact Injective.retract (restrict_dimension h)
    (Algebra.TensorProduct.includeLeft : R →ₐ[R] R ⊗[K] L).toLinearMap (project R f)
    (project_one hf)

theorem finite (K L R : Type) [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [Algebra.FiniteType L (L ⊗[K] R)] : Algebra.FiniteType K R := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := L) (A := L ⊗[K] R)
  choose t ht using fun z : L ⊗[K] R => TensorProduct.exists_finset z
  let S := (s.biUnion t).image Prod.snd
  let B := Algebra.adjoin K (S : Set R)
  let j : L ⊗[K] B →ₐ[L] L ⊗[K] R := Algebra.TensorProduct.map (AlgHom.id L L) B.val
  have hj : ⊤ ≤ j.range := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro z hz
    rw [ht z]
    refine Subalgebra.sum_mem _ fun u hu => ?_
    have hu' : u.2 ∈ B := Algebra.subset_adjoin (Finset.mem_image_of_mem Prod.snd
      (Finset.mem_biUnion.mpr ⟨z,hz,hu⟩))
    exact ⟨u.1 ⊗ₜ[K] (⟨u.2,hu'⟩ : B),Algebra.TensorProduct.map_tmul _ _ _ _⟩
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  let p := (project R f).restrictScalars K ∘ₗ (Algebra.TensorProduct.comm K L R).toLinearMap
  have hp (x : R) (c : L) : p (c ⊗ₜ[K] x) = f c • x := by
    change project R f ((Algebra.TensorProduct.comm K L R) (c ⊗ₜ[K] x)) = _
    rw [Algebra.TensorProduct.comm_tmul,project_tmul]
  have hin (z : L ⊗[K] B) : p (j z) ∈ B := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add];exact B.add_mem hx hy
    | tmul c b =>
      rw [show j = _ from rfl,Algebra.TensorProduct.map_tmul,hp]
      exact B.smul_mem b.property _
  refine ⟨S,top_unique ?_⟩
  intro x _
  obtain ⟨z,hz⟩ := hj (show (1:L) ⊗ₜ[K] x ∈ (⊤ : Subalgebra L (L ⊗[K] R)) from Algebra.mem_top)
  change j z = (1:L) ⊗ₜ[K] x at hz
  have hx := hin z
  rwa [hz,hp,hf,one_smul] at hx

end Vertex.ScalarRestriction

theorem RingConclusion.descend (h : RingConclusion L S) (e : L ⊗[K] R ≃ₐ[L] S) :
    RingConclusion K R := by
  let := h.finite
  let := h.domain
  let := h.normal
  let := Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  let := Vertex.ScalarRestriction.finite K L R
  let φ := (Algebra.TensorProduct.comm K R L).toRingEquiv.trans e.toRingEquiv
  let := Function.Injective.isDomain φ φ.injective
  let := IsIntegrallyClosed.of_equiv φ.symm
  obtain ⟨_,n,hn⟩ := Vertex.gorenstein_equiv φ h.gorenstein
  exact ⟨inferInstance,Function.Injective.isDomain _
      (Vertex.ScalarRestriction.include_injective K L R),
    Vertex.ScalarRestriction.normal K L R,Algebra.FiniteType.isNoetherianRing K R,
    n,Vertex.ScalarRestriction.self_dimension hn⟩

end CharTwo
