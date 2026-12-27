import PhaseTwo.HeightTransport

/-!
# Descent criterion for subspaces over an algebraic extension

For a vector in the large subspace one tests its transport over
zero-dimensional local rings. Taking all linear coefficients is then
legitimate even when the two copies of the field do not form a reduced
tensor product.
-/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {T : Type} [CommRing T] [Algebra L T] [Algebra K T] [IsScalarTower K L T]
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
  {e : R →+* S} (h : Scalar.Extends K L e)

include h in
theorem ground_scale (c : K) (x : R) :
    e (c • x) = algebraMap K L c • e x := by
  rw [Algebra.smul_def,map_mul,h.scalar,Algebra.smul_def]

variable {ι : Type} {s : Finset ι} {a : ι → L} {y : ι → R} {x : S}

theorem transport_sum (g : L →ₐ[K] T) (c : T →ₗ[L] L) (f : S →ₗ[L] L)
    (hx : ∑ i ∈ s, a i • e (y i) = x) :
    f (slice c (transport h g x)) = ∑ i ∈ s, f (e (y i)) • c (g (a i)) := by
  rw [← hx,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [transport_ground,slice_tmul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem part_sum (b : L →ₗ[K] K) (f : S →ₗ[L] L)
    (hx : ∑ i ∈ s, a i • e (y i) = x) :
    f (e (h.part b x)) = Bar.FiniteGroup.slice b (∑ i ∈ s, f (e (y i)) ⊗ₜ[K] a i) := by
  rw [← hx,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.part_smul,ground_scale h,map_smul,Bar.FiniteGroup.slice_simple,
    IsScalarTower.algebraMap_smul]

omit [Algebra K T] [IsScalarTower K L T] [Algebra K R] in
theorem local_zero (r : L ⊗[K] L →ₐ[L] T) (f : S →ₗ[L] L)
    (hz : ∀ c : T →ₗ[L] L, ∑ i ∈ s, f (e (y i)) • c (r ((1 : L) ⊗ₜ[K] a i)) = 0) :
    r (∑ i ∈ s, f (e (y i)) ⊗ₜ[K] a i) = 0 := by
  by_contra hn
  obtain ⟨c,hc⟩ := Module.Projective.exists_dual_ne_zero L hn
  apply hc
  rw [map_sum,map_sum,← hz c]
  exact Finset.sum_congr rfl fun i _ => by rw [Scalar.map_tmul L r,map_smul]

variable [Normal K L]

theorem annihilate (f : S →ₗ[L] L)
    (hz : ∀ (T : Type) [CommRing T] [Algebra L T] [Algebra K T] [IsScalarTower K L T]
      [IsLocalRing T] [Ring.KrullDimLE 0 T] (g : L →ₐ[K] T) (c : T →ₗ[L] L),
      f (slice c (transport h g x)) = 0) (b : L →ₗ[K] K) :
    f (e (h.part b x)) = 0 := by
  obtain ⟨s,hs⟩ := h.expand x
  rw [part_sum h b f hs]
  suffices ∑ i ∈ s, f (e (h.part ((Scalar.basis K L).coord i) x)) ⊗ₜ[K] Scalar.basis K L i = 0
    by rw [this,map_zero]
  apply eq_zero_of_localization
  intro P hP
  let U := Localization.AtPrime P
  let := Scalar.local_tensor_dim_zero P
  let r := IsScalarTower.toAlgHom L (L ⊗[K] L) U
  let g := (r.restrictScalars K).comp includeRight
  refine local_zero r f (e := e) (s := s) (a := Scalar.basis K L)
    (y := fun i => h.part ((Scalar.basis K L).coord i) x) fun c => ?_
  exact (transport_sum h g c f hs).symm.trans (hz U g c)

theorem descend {W : Submodule L S}
    (hz : ∀ (T : Type) [CommRing T] [Algebra L T] [Algebra K T] [IsScalarTower K L T]
      [IsLocalRing T] [Ring.KrullDimLE 0 T] (g : L →ₐ[K] T) (c : T →ₗ[L] L),
      slice c (transport h g x) ∈ W) (b : L →ₗ[K] K) :
    e (h.part b x) ∈ W := by
  by_contra hn
  obtain ⟨f,hf,hg⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hf
  refine annihilate h f (x := x) ?_ b
  intro T _ _ _ _ _ _ g c
  have hm : f (slice c (transport h g x)) ∈ W.map f := ⟨_,hz T g c,rfl⟩
  rwa [hg,Submodule.mem_bot] at hm

end
end PhaseTwo.HeightField
