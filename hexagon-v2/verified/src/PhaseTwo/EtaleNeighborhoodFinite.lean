import CharTwo.VertexOrbitOpenFlat
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Reducing tensor tests on submodules of free modules to ideals -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {ι : Type}


/-- The ideal test for flatness, stated with arbitrary ideals. -/
def IdealTest (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ I : Ideal R, Function.Injective (I.subtype.lTensor S)

theorem finite_coords (h : IdealTest R S) (T : Finset ι) (f : M →ₗ[R] (ι →₀ R))
    (hf : Function.Injective f) (hs : ∀ x i, i ∉ T → f x i = 0) :
    Function.Injective (f.lTensor S) := by
  classical
  induction T using Finset.induction_on generalizing M with
  | empty =>
    have he (x : M) : x = 0 := by
      apply hf
      rw [map_zero]
      exact Finsupp.ext fun i => hs x i (Finset.notMem_empty _)
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul a x => rw [he x,TensorProduct.tmul_zero]
    | add _ _ h₁ h₂ => rw [h₁,h₂,add_zero]
  | @insert i T _ ih =>
    let g : M →ₗ[R] R := (Finsupp.lapply i).comp f
    let p := g.rangeRestrict
    have hp : Function.Surjective p := by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
    let k := (LinearMap.ker p).subtype
    have hk : Function.Injective (f.comp k) :=
      hf.comp (LinearMap.ker p).subtype_injective
    have hr (x : LinearMap.ker p) (j : ι) (hj : j ∉ T) : f (k x) j = 0 := by
      by_cases hji : j = i
      · subst j
        exact congrArg Subtype.val (show p x.val = 0 from x.property)
      exact hs _ _ (by simp [hji,hj])
    have hi := ih (f.comp k) hk hr
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hc : p.lTensor S z = 0 := by
      apply h g.range
      rw [map_zero,← LinearMap.comp_apply,← LinearMap.lTensor_comp]
      change g.lTensor S z = 0
      rw [show g = _ from rfl,LinearMap.lTensor_comp,LinearMap.comp_apply,hz,map_zero]
    obtain ⟨w,rfl⟩ := (lTensor_exact S (LinearMap.exact_subtype_ker_map p) hp z).mp hc
    have hw : w = 0 := (injective_iff_map_eq_zero _).mp hi w
      (by rw [LinearMap.lTensor_comp,LinearMap.comp_apply]; exact hz)
    rw [hw,map_zero]

def limited (f : M →ₗ[R] (ι →₀ R)) (T : Finset ι) : Submodule R M where
  carrier := {x | ∀ i, i ∉ T → f x i = 0}
  zero_mem' i _ := by rw [map_zero,Finsupp.zero_apply]
  add_mem' hx hy i hi := by rw [map_add,Finsupp.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' c x hx i hi := by rw [map_smul,Finsupp.smul_apply,hx i hi,smul_zero]

theorem inclusion_tensor {P Q : Submodule R M} (h : P ≤ Q) (x : S ⊗[R] P) :
    Q.subtype.lTensor S ((Submodule.inclusion h).lTensor S x) = P.subtype.lTensor S x := by
  rw [← LinearMap.comp_apply,← LinearMap.lTensor_comp]
  rfl

theorem finite_limit (f : M →ₗ[R] (ι →₀ R)) (z : S ⊗[R] M) :
    ∃ (T : Finset ι) (x : S ⊗[R] limited f T), (limited f T).subtype.lTensor S x = z := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    have hx : x ∈ limited f (f x).support :=
      fun _ hi => Finsupp.notMem_support_iff.mp hi
    exact ⟨_,a ⊗ₜ[R] (⟨x,hx⟩ : limited f (f x).support),LinearMap.lTensor_tmul _ _ _ _⟩
  | add z w hz hw =>
    obtain ⟨T,x,rfl⟩ := hz
    obtain ⟨U,y,rfl⟩ := hw
    have ht : limited f T ≤ limited f (T ∪ U) :=
      fun _ hx i hi => hx i fun h => hi (Finset.mem_union_left U h)
    have hu : limited f U ≤ limited f (T ∪ U) :=
      fun _ hx i hi => hx i fun h => hi (Finset.mem_union_right T h)
    exact ⟨_,(Submodule.inclusion ht).lTensor S x + (Submodule.inclusion hu).lTensor S y,
      by rw [map_add,inclusion_tensor,inclusion_tensor]⟩

theorem free_injective (h : IdealTest R S) (f : M →ₗ[R] (ι →₀ R))
    (hf : Function.Injective f) : Function.Injective (f.lTensor S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨T,x,rfl⟩ := finite_limit f z
  have hi := finite_coords h T (f.comp (limited f T).subtype)
    (hf.comp (limited f T).subtype_injective) (fun x => x.property)
  have hx : x = 0 := (injective_iff_map_eq_zero _).mp hi x
    (by rw [LinearMap.lTensor_comp,LinearMap.comp_apply]; exact hz)
  rw [hx,map_zero]

end
end PhaseTwo.EtaleNeighborhood
