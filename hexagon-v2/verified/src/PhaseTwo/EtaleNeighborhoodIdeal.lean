import PhaseTwo.EtaleNeighborhoodFinite

/-! # The ideal criterion implies flatness on arbitrary modules -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {ι : Type}


theorem free_presentation (N : Type) [AddCommGroup N] [Module R N] :
    ∃ p : (N →₀ R) →ₗ[R] N, Function.Surjective p :=
  ⟨Finsupp.linearCombination R id,fun y =>
    ⟨Finsupp.single y 1,by rw [Finsupp.linearCombination_single,one_smul]; rfl⟩⟩

theorem from_kernel (p : M →ₗ[R] N) (hp : Function.Surjective p)
    (x : S ⊗[R] M) (hx : p.lTensor S x = 0) :
    ∃ y : S ⊗[R] (LinearMap.ker p), (LinearMap.ker p).subtype.lTensor S y = x :=
  (lTensor_exact S (LinearMap.exact_subtype_ker_map p) hp x).mp hx

/-- Pull back the given injection to a free presentation of its target.
Right exactness then reduces injectivity to the free target case. -/
theorem via_presentation {A : Type} [AddCommGroup A] [Module R A]
    (p : A →ₗ[R] N) (hp : Function.Surjective p)
    (h : ∀ {W : Type} [AddCommGroup W] [Module R W] (u : W →ₗ[R] A),
      Function.Injective u → Function.Injective (u.lTensor S))
    (f : M →ₗ[R] N) (hf : Function.Injective f) : Function.Injective (f.lTensor S) := by
  let P : Submodule R (A × M) :=
    LinearMap.ker (p.comp (LinearMap.fst R A M) - f.comp (LinearMap.snd R A M))
  let u := (LinearMap.fst R A M).comp P.subtype
  let v := (LinearMap.snd R A M).comp P.subtype
  have he (x : P) : p (u x) = f (v x) := sub_eq_zero.mp x.property
  have hu : Function.Injective u := by
    intro x y hxy
    refine Subtype.ext (Prod.ext hxy (hf ?_))
    change f (v x) = f (v y)
    rw [← he,← he,hxy]
  have hv : Function.Surjective v := by
    intro m
    obtain ⟨a,ha⟩ := hp (f m)
    exact ⟨⟨(a,m),sub_eq_zero.mpr ha⟩,rfl⟩
  let r := ((LinearMap.ker p).subtype.prod (0 : (LinearMap.ker p) →ₗ[R] M)).codRestrict P
    (fun x => sub_eq_zero.mpr (show p x.val = f 0 by rw [map_zero]; exact x.property))
  have hr : u.comp r = (LinearMap.ker p).subtype := rfl
  have hz : v.comp r = 0 := rfl
  have hc : p.comp u = f.comp v := LinearMap.ext he
  apply (injective_iff_map_eq_zero _).mpr
  intro z hzero
  obtain ⟨y,rfl⟩ := LinearMap.lTensor_surjective S hv z
  have hy : p.lTensor S (u.lTensor S y) = 0 := by
    rw [← LinearMap.comp_apply,← LinearMap.lTensor_comp,hc,
      LinearMap.lTensor_comp,LinearMap.comp_apply,hzero]
  obtain ⟨t,ht⟩ := from_kernel p hp _ hy
  rw [← hr,LinearMap.lTensor_comp,LinearMap.comp_apply] at ht
  rw [← h u hu ht,← LinearMap.comp_apply,← LinearMap.lTensor_comp,hz,
    LinearMap.lTensor_zero,LinearMap.zero_apply]

theorem ideal_flat (h : IdealTest R S) : Flat R S := by
  intro M N _ _ _ _ f hf
  obtain ⟨p,hp⟩ := free_presentation (R := R) N
  exact via_presentation p hp (fun _ => free_injective h _) f hf

end
end PhaseTwo.EtaleNeighborhood
