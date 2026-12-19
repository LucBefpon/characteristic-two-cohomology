import CharTwo.ScalarTensor
import CharTwo.TensorCoefficients

/-!
# Recognizing scalar extensions by their coefficients

The target algebra need only be an algebra over L. All descent
maps use the underlying ring maps, so the test applies also to
quotients and subalgebras constructed over different fields.
-/
namespace CharTwo.Scalar
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable (K L : Type) [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]

def Extends (i : A →+* B) : Prop :=
  ∃ e : L ⊗[K] A ≃ₐ[L] B, ∀ a, e ((1 : L) ⊗ₜ[K] a) = i a

abbrev Idx := ↥(Module.Basis.ofVectorSpaceIndex K L)

def basis : Module.Basis (Idx K L) K L := Module.Basis.ofVectorSpace K L

theorem tensor_sum (x : L ⊗[K] A) :
    ∃ s : Finset (Idx K L), ∑ j ∈ s, basis K L j ⊗ₜ[K] slice ((basis K L).coord j) x = x := by
  classical
  let b := basis K L
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := A) b
  have hv (i : Idx K L) : e x i = slice (b.coord i) x :=
    TensorProduct.equivFinsuppOfBasisLeft_apply b _ _
  refine ⟨(e x).support,?_⟩
  have he : e.symm (e x) = (e x).sum fun i a => b i ⊗ₜ[K] a :=
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply b _
  rw [LinearEquiv.symm_apply_apply] at he
  exact (Finset.sum_congr rfl fun i _ => congrArg (fun a => b i ⊗ₜ[K] a) (hv i).symm).trans he.symm

namespace Extends

theorem original (A : Type) [CommRing A] [Algebra K A] :
    Extends K L (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := A)).toRingHom :=
  ⟨AlgEquiv.refl,fun _ => rfl⟩

variable {K L} {i : A →+* B} (h : Extends K L i)

def equiv : L ⊗[K] A ≃ₐ[L] B := h.choose

theorem equiv_one (a : A) : h.equiv ((1 : L) ⊗ₜ[K] a) = i a := h.choose_spec a

theorem equiv_tmul (c : L) (a : A) : h.equiv (c ⊗ₜ[K] a) = c • i a := by
  rw [← smul_one,map_smul,h.equiv_one]

include h in
theorem scalar (c : K) : i (algebraMap K A c) = algebraMap L B (algebraMap K L c) := by
  rw [← h.equiv_one,← Algebra.TensorProduct.includeRight_apply,
    AlgHom.commutes,IsScalarTower.algebraMap_apply K L,AlgEquiv.commutes]

def part (u : L →ₗ[K] K) : B →+ A :=
  (slice u).toAddMonoidHom.comp h.equiv.symm.toAlgHom.toRingHom.toAddMonoidHom

theorem part_smul (u : L →ₗ[K] K) (c : L) (a : A) :
    h.part u (c • i a) = u c • a := by
  change slice u (h.equiv.symm (c • i a)) = _
  rw [← h.equiv_tmul,AlgEquiv.symm_apply_apply,slice_tmul]

theorem part_apply (u : L →ₗ[K] K) (a : A) : h.part u (i a) = u 1 • a := by
  simpa only [one_smul] using h.part_smul u 1 a

theorem expand (x : B) :
    ∃ s : Finset (Idx K L), ∑ j ∈ s, basis K L j • i (h.part ((basis K L).coord j) x) = x := by
  obtain ⟨s,hs⟩ := tensor_sum K L (h.equiv.symm x)
  have he := congrArg h.equiv hs
  simp only [map_sum,h.equiv_tmul,AlgEquiv.apply_symm_apply] at he
  exact ⟨s,he⟩

theorem part_sum (s : Finset (Idx K L)) (v : Idx K L → A) {j : Idx K L} (hj : j ∈ s) :
    h.part ((basis K L).coord j) (∑ k ∈ s, basis K L k • i (v k)) = v j := by
  classical
  rw [map_sum,Finset.sum_eq_single_of_mem j hj]
  · rw [h.part_smul,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same,one_smul]
  intro k _ hk
  rw [h.part_smul,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_eq_of_ne hk.symm,zero_smul]

include h in
theorem independent (s : Finset (Idx K L)) (v : Idx K L → A)
    (hz : ∑ k ∈ s, basis K L k • i (v k) = 0) {j : Idx K L} (hj : j ∈ s) : v j = 0 := by
  rw [← h.part_sum s v hj,hz,map_zero]

include h in
theorem injective : Function.Injective i := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  intro a b he
  have e := congrArg (h.part u) he
  rwa [h.part_apply,h.part_apply,hu,one_smul,one_smul] at e

theorem recognize (hs : ∀ c, i (algebraMap K A c) = algebraMap L B (algebraMap K L c))
    (hspan : ∀ x : B, x ∈ Submodule.span L (Set.range i))
    (hind : ∀ (s : Finset (Idx K L)) (v : Idx K L → A),
      ∑ k ∈ s, basis K L k • i (v k) = 0 → ∀ j ∈ s, v j = 0) : Extends K L i := by
  let : Algebra K B := Algebra.compHom B (algebraMap K L)
  let : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : A →ₐ[K] B := { __ := i, commutes' := hs }
  let e := extend L j
  have he (a) : e ((1 : L) ⊗ₜ[K] a) = i a := extend_one L j a
  have onto : Function.Surjective e := by
    have hle : Submodule.span L (Set.range i) ≤ LinearMap.range e.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact ⟨(1 : L) ⊗ₜ[K] a,he a⟩
    exact fun x => hle (hspan x)
  have hinj : Function.Injective e := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨s,he'⟩ := tensor_sum K L x
    let v := fun k => slice ((basis K L).coord k) x
    have hz : ∑ k ∈ s, basis K L k • i (v k) = 0 := by
      refine Eq.trans ?_ ((congrArg e he').trans hx)
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [← smul_one,map_smul,he]
    rw [← he']
    exact Finset.sum_eq_zero fun k hk => by
      change basis K L k ⊗ₜ[K] v k = 0
      rw [hind s v hz _ hk,TensorProduct.tmul_zero]
  exact ⟨AlgEquiv.ofBijective e ⟨hinj,onto⟩,he⟩

include h in
theorem spans (x : B) : x ∈ Submodule.span L (Set.range i) := by
  obtain ⟨s,hs⟩ := h.expand x
  rw [← hs]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

theorem part_mul (u : L →ₗ[K] K) (x : B) (a : A) :
    h.part u (x * i a) = h.part u x * a := by
  obtain ⟨s,hs⟩ := h.expand x
  rw [← hs,Finset.sum_mul,map_sum,map_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by
    rw [smul_mul_assoc,← map_mul,h.part_smul,h.part_smul,smul_mul_assoc]

theorem part_natural {C D : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra L D]
    {j : C →+* D} (k : Extends K L j) (f : A →ₐ[K] C) (g : B →ₐ[L] D)
    (he : ∀ a, g (i a) = j (f a)) (u : L →ₗ[K] K) (x : B) :
    k.part u (g x) = f (h.part u x) := by
  obtain ⟨s,hs⟩ := h.expand x
  rw [← hs,map_sum,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,he,k.part_smul,h.part_smul,map_smul]

end Extends
end
end CharTwo.Scalar
