import PhaseTwo.ChartAway
import CharTwo.VertexOrbitOpenPrincipal
import CharTwo.VertexOrbitOpenGeneric

/-! # A principal open in the image of a dominant affine morphism -/
namespace PhaseTwo.SeparablePoint
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
open CharTwo.OrbitOpen Chart Algebra.TensorProduct
open CharTwo.ExtensionA204.IntegrationDischarge

variable [IsAlgClosed K] [Algebra.FiniteType K S]

theorem lift_faithful (f : R →ₐ[K] S) (hf : OrbitOpen.FaithfullyFlat f.toRingHom)
    (x : R →ₐ[K] K) : ∃ y : S →ₐ[K] K, y.comp f = x := by
  let := f.toAlgebra
  let := x.toAlgebra
  let g : S →ₐ[R] S ⊗[R] K := includeLeft
  have h : OrbitOpen.Faithful R S := hf
  have hn : Nontrivial (S ⊗[R] K) := (h.pure K).nontrivial
  have he (r : R) : g (f r) = 1 ⊗ₜ[R] x r := by
    change (algebraMap R S r) ⊗ₜ[R] (1:K) = 1 ⊗ₜ[R] algebraMap R K r
    simpa only [Algebra.smul_def,mul_one] using
      (TensorProduct.smul_tmul (R := R) r (1 : S) (1 : K))
  obtain ⟨m,hm,hM⟩ := Ideal.exists_le_maximal (RingHom.ker g) (RingHom.ker_ne_top g)
  obtain ⟨y,hy⟩ := Vertex.maximal_character K m
  refine ⟨y,AlgHom.ext fun r => ?_⟩
  have hh : f (r - algebraMap K R (x r)) ∈ RingHom.ker g := by
    rw [RingHom.mem_ker,he,map_sub,x.commutes,Algebra.algebraMap_self_apply,
      sub_self,TensorProduct.tmul_zero]
  have hq := hM hh
  rw [← hy,RingHom.mem_ker,map_sub,f.commutes,map_sub,y.commutes,
    Algebra.algebraMap_self_apply,sub_eq_zero] at hq
  exact hq

theorem open_range (f : R →ₐ[K] S) [IsDomain S] (hi : Function.Injective f) :
    ∃ r : R, r ≠ 0 ∧ ∀ x : R →ₐ[K] K, x r ≠ 0 → ∃ y : S →ₐ[K] K, y.comp f = x := by
  obtain ⟨r,hr,h⟩ := generic_free f hi
  refine ⟨r,hr,fun x hx => ?_⟩
  let := loc_type K (f r)
  have hu := isUnit_iff_ne_zero.mpr hx
  obtain ⟨z,hz⟩ := lift_faithful (awayAlg f r)
    (h.faithful ((map_ne_zero_iff _ hi).mpr hr)) (awayLiftAlgHom x hu)
  refine ⟨z.comp (loc K _),AlgHom.ext fun a => ?_⟩
  have hh := DFunLike.congr_fun hz (loc K r a)
  rw [AlgHom.comp_apply,show awayAlg f r (loc K r a) = loc K (f r) (f a)
      from away_apply f r a] at hh
  exact hh.trans (DFunLike.congr_fun (loc_eval hu) a)

theorem open_image (f : R →ₐ[K] S) [IsDomain S] (hi : Function.Injective f)
    {t : S} (ht : t ≠ 0) :
    ∃ r : R, r ≠ 0 ∧ ∀ x : R →ₐ[K] K, x r ≠ 0 →
      ∃ y : S →ₐ[K] K, y.comp f = x ∧ y t ≠ 0 := by
  let := loc_type K t
  let := IsLocalization.Away.isDomain (Localization.Away t) ht
  obtain ⟨r,hr,h⟩ := open_range ((loc K t).comp f) ((away_injective ht).comp hi)
  refine ⟨r,hr,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := h x hx
  exact ⟨y.comp (loc K t),hy,((loc_unit K t).map y).ne_zero⟩

end
end PhaseTwo.SeparablePoint
