import PhaseTwo.ManuscriptOrbitDoubleAway

/-!
# Nonzero fibers of the height family

Evaluation at the residue of the height parameter gives the inverse
of coefficient extension. The residue field need not be perfect.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

open Algebra.TensorProduct

variable (W : Increasing K R) [Algebra (Polynomial K) L] [IsScalarTower K (Polynomial K) L]
    (hz : IsUnit (algebraMap (Polynomial K) L Polynomial.X))

include hz in
theorem onto (ht : W.space (-1) = ⊥) : Function.Surjective (fromCoeff W hz) := by
  have mem (x : W.rees) : (1 : L) ⊗ₜ[Polynomial K] x ∈ (fromCoeff W hz).range := by
    induction x using W.toIndexedAlgebra.induction with
    | zero => rw [TensorProduct.tmul_zero]; exact Subalgebra.zero_mem _
    | add x y hx hy => rw [TensorProduct.tmul_add]; exact Subalgebra.add_mem _ hx hy
    | hom i x =>
      by_cases hi : 0 ≤ i
      · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
        rw [← laurent_apply W hz,IndexedAlgebra.incl_val,LaurentPolynomial.single_eq_C_mul_T,map_mul]
        apply Subalgebra.mul_mem
        · exact ⟨1 ⊗ₜ[K] x.val,(fromCoeff_tmul W hz 1 x.val).trans (by rw [map_one,one_mul])⟩
        have he : LaurentPolynomial.T (R := R) (n : ℤ) = W.parameter.val ^ n := by
          change _ = LaurentPolynomial.T (R := R) 1 ^ n
          rw [LaurentPolynomial.T_pow,mul_one]
        rw [he,map_pow,laurent_apply,parameter]
        exact Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ _) _
      have hx := W.mono (show i ≤ -1 by omega) x.property
      rw [ht,Submodule.mem_bot] at hx
      have h0 : x = 0 := Subtype.ext hx
      rw [h0,map_zero,TensorProduct.tmul_zero]
      exact Subalgebra.zero_mem _
  intro y
  change y ∈ (fromCoeff W hz).range
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy
  | tmul c a =>
    have h := Subalgebra.smul_mem (fromCoeff W hz).range (mem a) c
    rwa [TensorProduct.smul_tmul',smul_eq_mul,mul_one] at h

def evaluate (hz : IsUnit (algebraMap (Polynomial K) L Polynomial.X)) :
    LaurentPolynomial R →+* L ⊗[K] R :=
  LaurentPolynomial.eval₂ (includeRight : R →ₐ[K] L ⊗[K] R).toRingHom
    (hz.map (algebraMap L (L ⊗[K] R))).unit

def onRees (hz : IsUnit (algebraMap (Polynomial K) L Polynomial.X)) :
    W.rees →ₐ[K] L ⊗[K] R where
  __ := (evaluate hz).comp W.rees.val.toRingHom
  commutes' c := by
    let f : R →ₐ[K] L ⊗[K] R := includeRight
    exact (LaurentPolynomial.eval₂_C f.toRingHom _ (algebraMap K R c)).trans (f.commutes c)

omit [IsScalarTower K (Polynomial K) L] in
theorem at_z : onRees W hz W.parameter =
    algebraMap L (L ⊗[K] R) (algebraMap (Polynomial K) L Polynomial.X) := by
  let u := (hz.map (algebraMap L (L ⊗[K] R))).unit
  exact (LaurentPolynomial.eval₂_T (includeRight : R →ₐ[K] L ⊗[K] R).toRingHom u 1).trans
    (congrArg Units.val (zpow_one u))

def onFamily (hz : IsUnit (algebraMap (Polynomial K) L Polynomial.X)) :
    W.rees →ₐ[Polynomial K] L ⊗[K] R where
  __ := (onRees W hz).toRingHom
  commutes' p := by
    have he : (onRees W hz).comp (IsScalarTower.toAlgHom K (Polynomial K) W.rees) =
        (IsScalarTower.toAlgHom K L (L ⊗[K] R)).comp (IsScalarTower.toAlgHom K (Polynomial K) L) := by
      apply Polynomial.algHom_ext
      change onRees W hz (algebraMap (Polynomial K) W.rees Polynomial.X) = _
      rw [W.scalar_polynomial,Polynomial.aeval_X,at_z]
      rfl
    exact (DFunLike.congr_fun he p).trans (IsScalarTower.algebraMap_apply _ L _ p).symm

def inverse (hz : IsUnit (algebraMap (Polynomial K) L Polynomial.X)) :
    L ⊗[Polynomial K] W.rees →ₐ[L] L ⊗[K] R :=
  Algebra.TensorProduct.lift (Algebra.ofId L _) (onFamily W hz)
    (fun _ _ => Algebra.commutes _ _)

theorem inverse_map :
    (inverse W hz).toRingHom.comp (laurentMap W hz) = evaluate hz := by
  let := away W
  apply IsLocalization.ringHom_ext (Submonoid.powers W.parameter)
  apply RingHom.ext
  intro x
  change inverse W hz (laurentMap W hz x.val) = evaluate hz x.val
  rw [laurent_apply]
  change algebraMap L (L ⊗[K] R) 1 * _ = _
  rw [map_one,one_mul]
  rfl

theorem left : Function.LeftInverse (inverse W hz) (fromCoeff W hz) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul c a =>
    rw [fromCoeff_tmul,map_mul,AlgHom.commutes]
    have ha := DFunLike.congr_fun (inverse_map W hz) (LaurentPolynomial.C a)
    change inverse W hz (laurentMap W hz _) = _ at ha
    rw [ha]
    have hc : evaluate hz (LaurentPolynomial.C a) = (1 : L) ⊗ₜ[K] a :=
      LaurentPolynomial.eval₂_C (includeRight : R →ₐ[K] L ⊗[K] R).toRingHom
        (hz.map (algebraMap L (L ⊗[K] R))).unit a
    rw [hc,← Algebra.smul_def,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

def nonzeroFiber (hz : IsUnit (algebraMap (Polynomial K) L Polynomial.X))
    (ht : W.space (-1) = ⊥) : L ⊗[Polynomial K] W.rees ≃ₐ[L] L ⊗[K] R :=
  (AlgEquiv.ofBijective (fromCoeff W hz) ⟨(left W hz).injective,onto W hz ht⟩).symm

end PhaseTwo.ManuscriptOrbit.Double
