import IndBExactCover
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
Descent of the chart ideals. The two prolongations of an ideal agree
literally on the overlap. Use preservation of exactness to show the
ideal is extended, and purity to see that contraction is its inverse.
-/
noncomputable section
namespace IndB.Ideals
open CharTwo.OrbitOpen
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem contract (h : Pure R S) (I : Ideal R) :
    (I.map (algebraMap R S)).comap (algebraMap R S) = I := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro x hx
  let q := Ideal.Quotient.mk I
  have he (a : S) (ha : a ∈ I.map (algebraMap R S)) :
      a ⊗ₜ[R] q 1 = 0 := by
    change a ∈ Ideal.span (algebraMap R S '' (I : Set R)) at ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r,hr,rfl⟩ := hz
      have hz : q r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
      rw [Algebra.algebraMap_eq_smul_one,TensorProduct.smul_tmul,Algebra.smul_def,
        map_one,mul_one]
      exact (congrArg (fun v => (1:S) ⊗ₜ[R] v) hz).trans (TensorProduct.tmul_zero _ _)
    | add z w _ _ hz hw => rw [TensorProduct.add_tmul,hz,hw,zero_add]
    | zero => rw [TensorProduct.zero_tmul]
    | smul a z _ hz => rw [←TensorProduct.smul_tmul',hz,smul_zero]
  have hv := he _ hx
  rw [Algebra.algebraMap_eq_smul_one,TensorProduct.smul_tmul,Algebra.smul_def,
    map_one,mul_one] at hv
  exact Ideal.Quotient.eq_zero_iff_mem.mp (show q x = 0 from h (R ⧸ I)
    (hv.trans (TensorProduct.tmul_zero _ _).symm))

theorem extend (h : Flat R S) (I : Ideal S)
    (hi : I.map (includeLeft : S →ₐ[R] S ⊗[R] S).toRingHom ≤
      I.map (includeRight : S →ₐ[R] S ⊗[R] S).toRingHom) :
    (I.comap (algebraMap R S)).map (algebraMap R S) = I := by
  let J := I.comap (algebraMap R S)
  let p := Algebra.linearMap R (S ⧸ I)
  have ex : Function.Exact J.subtype p := by
    intro r
    change p r = 0 ↔ r ∈ LinearMap.range J.subtype
    rw [Submodule.range_subtype]
    exact Ideal.Quotient.eq_zero_iff_mem
  let q := Algebra.TensorProduct.map (AlgHom.id R S) (Ideal.Quotient.mkₐ R I)
  have hk : I.map (includeRight : S →ₐ[R] S ⊗[R] S).toRingHom ≤ RingHom.ker q.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro v hv
    change q ((1:S) ⊗ₜ[R] v) = 0
    have hz : Ideal.Quotient.mkₐ R I v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
    rw [Algebra.TensorProduct.map_tmul,hz,TensorProduct.tmul_zero]
  have hm (w : S ⊗[R] J) :
      TensorProduct.rid R S (J.subtype.lTensor S w) ∈ J.map (algebraMap R S) := by
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add,map_add]; exact Ideal.add_mem _ hu hv
    | tmul s y =>
      rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ y.property)
  refine le_antisymm Ideal.map_comap_le ?_
  intro x hx
  have hx' : q (x ⊗ₜ[R] (1:S)) = 0 := hk (hi (Ideal.mem_map_of_mem _ hx))
  rw [Algebra.TensorProduct.map_tmul,map_one,AlgHom.id_apply] at hx'
  have hp : p.lTensor S (x ⊗ₜ[R] (1:R)) = 0 := by
    rw [LinearMap.lTensor_tmul,Algebra.linearMap_apply,map_one,hx']
  obtain ⟨w,hw⟩ := (preserve h ex _).mp hp
  have hv := hm w
  rwa [hw,TensorProduct.rid_tmul,one_smul] at hv

variable {K : Type} [Field K] [Algebra K R] [Algebra K S]

omit [Algebra R S] in
theorem descend {f : R →ₐ[K] S} (hf : Cover f) (I : Ideal S)
    (h : ∀ {T : Type} [CommRing T] [Algebra K T] (u v : S →ₐ[K] T),
      u.comp f = v.comp f → I.map u.toRingHom = I.map v.toRingHom) :
    (I.comap f.toRingHom).map f.toRingHom = I := by
  let := f.toAlgebra
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have hh : Faithful R S := hf.ff
  apply extend hh.flat
  let u : S →ₐ[R] S ⊗[R] S := includeLeft
  let v : S →ₐ[R] S ⊗[R] S := includeRight
  exact (h (u.restrictScalars K) (v.restrictScalars K)
    (AlgHom.ext fun x => (u.commutes x).trans (v.commutes x).symm)).le

omit [Algebra R S] in
theorem map_injective {f : R →ₐ[K] S} (hf : Cover f) :
    Function.Injective (Ideal.map f.toRingHom) := by
  let := f.toAlgebra
  have hh : Faithful R S := hf.ff
  intro I J he
  exact (contract hh.pure I).symm.trans
    ((congrArg (Ideal.comap f.toRingHom) he).trans (contract hh.pure J))

#print axioms descend
#print axioms map_injective
end IndB.Ideals
