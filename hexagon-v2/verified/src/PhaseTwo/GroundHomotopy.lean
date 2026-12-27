import ExtensionA204.ChowObstruction
import CharTwo.GeoBase
import CharTwo.ScalarArc

/-!
# Extending an affine-line contraction

This statement uses an actual polynomial homotopy on the coordinate
ring, with a rational point as its constant endpoint.
-/
namespace PhaseTwo.Ground
open CharTwo CharTwo.ExtensionA204.ChowObstruction Polynomial
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra L S] {j : R →+* S} (hj : Scalar.Extends K L j)

include hj in
theorem extended_ext {T : Type} [CommRing T] [Algebra L T] {f g : S →ₐ[L] T}
    (h : ∀ r, f (j r) = g (j r)) : f = g := by
  apply AlgHom.ext
  intro s
  obtain ⟨n,hn⟩ := hj.expand s
  rw [← hn,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,h]

include hj in
theorem homotopy_scalar (h : A1Contractible K R) :
    A1Contractible L S := by
  let : Algebra K S := Algebra.compHom S (algebraMap K L)
  let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨c,p,h₁,h₀⟩ := h
  let q : R[X] →ₐ[K] S[X] :=
    { toRingHom := mapRingHom j
      commutes' := fun a => by
        change (C (algebraMap K R a)).map j = C (algebraMap K S a)
        rw [map_C,hj.scalar]
        rfl }
  let b := (Scalar.extend L (q.comp c)).comp hj.equiv.symm.toAlgHom
  let v := (Scalar.extend L ((Algebra.ofId K L).comp p)).comp hj.equiv.symm.toAlgHom
  have hb (r : R) : b (j r) = (c r).map j := by
    rw [← hj.equiv_one,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_apply_apply,Scalar.extend_one]
    rfl
  have hv (r : R) : v (j r) = algebraMap K L (p r) := by
    rw [← hj.equiv_one,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_apply_apply,Scalar.extend_one]
    rfl
  refine ⟨b,v,extended_ext hj ?_,extended_ext hj ?_⟩
  · intro r
    have hr : (c r).eval 1 = r := DFunLike.congr_fun h₁ r
    change (b (j r)).eval 1 = j r
    rw [hb,Scalar.eval_map_one,hr]
  intro r
  have hr : (c r).eval 0 = algebraMap K R (p r) := DFunLike.congr_fun h₀ r
  change (b (j r)).eval 0 = algebraMap L S (v (j r))
  rw [hb,hv,eval_map,← map_zero j,eval₂_at_apply,hr,hj.scalar]

end
end PhaseTwo.Ground
