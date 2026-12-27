import PhaseTwo.ManuscriptLateConeDerivative
import PhaseTwo.ManuscriptLateConePoints

/-! # Corollary on translations, the action on all nullcone points

First translate by one square-zero coefficient times a fixed vector,
using the derivation on the reduced ring. Compose these translations
for the decomposition into central tangent directions. The resulting
point is uniquely specified by its linear coordinates.
-/
namespace PhaseTwo.ManuscriptLate.ConeDescent
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] [CharP K 2] [Algebra.FiniteType K A]
  {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G}

private def shift (x : L.Q →ₐ[K] R) (z : L.lie) {c : R} (h : c^2 = 0) :
    L.Q →ₐ[K] R where
  toFun p := c * x (L.contract z p) + x p
  map_zero' := by rw [map_zero,map_zero,mul_zero,add_zero]
  map_one' := by rw [Derivation.map_one_eq_zero,map_zero,mul_zero,zero_add,map_one]
  map_add' p q := by rw [map_add,map_add,mul_add,map_add,add_add_add_comm]
  map_mul' p q := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,map_mul,
      add_mul,mul_add,mul_add,mul_mul_mul_comm c _ c,← pow_two,h,zero_mul]
    ring
  commutes' a := by rw [Derivation.map_algebraMap,map_zero,mul_zero,zero_add,AlgHom.commutes]

variable [IsAlgClosed K]

theorem one_step (hs : Semisimple L) (hc : SimplyConnected L) (hπ : CentralIsogeny π)
    {z : L.lie} (hz : π.tangent z = 0) {c : R} (h : c^2 = 0) (x : L.Cone →ₐ[K] R) :
    ∃ y : L.Cone →ₐ[K] R, ∀ f, values y f = c * algebraMap K R (f z) + values x f := by
  let p := x.comp L.polyD.restrict
  let t := shift p z h
  have ht : L.polyD.equations.radical ≤ RingHom.ker t := by
    intro a ha
    have he : L.polyD.restrict a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    change c * x (L.polyD.restrict (L.contract z a)) + x (L.polyD.restrict a) = 0
    rw [contract_stable hs hc hπ hz he,he,map_zero,mul_zero,add_zero]
  refine ⟨Ideal.Quotient.liftₐ _ t (fun a ha => ht ha),fun f => ?_⟩
  change c * p (L.contract z (L.model.linear f)) + values x f = _
  rw [on_linear,AlgHom.commutes]

theorem translate (hs : Semisimple L) (hc : SimplyConnected L) (hπ : CentralIsogeny π)
    {w : Module.Dual K L.lie →ₗ[K] R} (hw : KernelOne π w) (x : L.Cone →ₐ[K] R) :
    ∃! y : L.Cone →ₐ[K] R, values y = w + values x := by
  obtain ⟨z,hz,h⟩ := hw.coordinates L.lieBasis
  let c := fun i => w (L.lieBasis.coord i)
  have ht (S : Finset L.Index) :
      ∃ y : L.Cone →ₐ[K] R, ∀ f,
        values y f = (∑ i ∈ S, c i * algebraMap K R (f (z i))) + values x f := by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨x,fun _ => by rw [Finset.sum_empty,zero_add]⟩
    | @insert i S hi ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨u,hu⟩ := one_step hs hc hπ (hz i) (hw.2 (L.lieBasis.coord i)) y
      exact ⟨u,fun f => by rw [hu,hy,Finset.sum_insert hi,add_assoc]⟩
  obtain ⟨y,hy⟩ := ht Finset.univ
  have he : values y = w + values x := LinearMap.ext fun f => by
    rw [LinearMap.add_apply,h]
    exact hy f
  exact ⟨y,he,fun _ hy' => values_ext (hy'.trans he.symm)⟩

end
end PhaseTwo.ManuscriptLate.ConeDescent
