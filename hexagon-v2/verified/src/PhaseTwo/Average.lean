import Extension.ConstantRees

/-!
# Retraction of the coefficients of an equivariant map

Only the values on the original algebra are averaged. Extension back
to the larger field gives a linear map of rational representations.
The retraction is allowed to have a nontrivial multiplicative defect.
-/
namespace PhaseTwo
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A B C D : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
  [CommRing C] [Algebra K C] [CommRing D] [Algebra L D]
  {i : A →+* B} {j : C →+* D} (hi : Scalar.Extends K L i) (hj : Scalar.Extends K L j)

include hi in
def retractOnBase (u : L →ₗ[K] K) (φ : B ≃ₐ[L] D) : A →ₗ[K] C where
  toFun x := hj.part u (φ (i x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' c x := by
    have h : φ (i (algebraMap K A c)) = j (algebraMap K C c) := by
      rw [hi.scalar, hj.scalar, AlgEquiv.commutes]
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, mul_comm, map_mul,
      map_mul, h, hj.part_mul, mul_comm]

def linearExtension (a : A →ₗ[K] C) : B →ₗ[L] D :=
  hj.equiv.toLinearMap.comp ((a.baseChange L).comp hi.equiv.symm.toLinearMap)

theorem linearExtension_base (a : A →ₗ[K] C) (x : A) :
    linearExtension hi hj a (i x) = j (a x) := by
  change hj.equiv ((a.baseChange L) (hi.equiv.symm (i x))) = _
  rw [← hi.equiv_one, AlgEquiv.symm_apply_apply, LinearMap.baseChange_tmul, hj.equiv_one]

theorem part_linearExtension (a : A →ₗ[K] C) (u : L →ₗ[K] K) (x : B) :
    hj.part u (linearExtension hi hj a x) = a (hi.part u x) := by
  obtain ⟨S, hs⟩ := hi.expand x
  rw [← hs, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, linearExtension_base, hj.part_smul, hi.part_smul, map_smul]

def average (u : L →ₗ[K] K) (φ : B ≃ₐ[L] D) : B →ₗ[L] D :=
  linearExtension hi hj (retractOnBase hi hj u φ)

theorem average_base (u : L →ₗ[K] K) (φ : B ≃ₐ[L] D) (x : A) :
    average hi hj u φ (i x) = j (hj.part u (φ (i x))) :=
  linearExtension_base hi hj _ _

/-- The retraction is a bimodule map over the original algebra. -/
theorem retract_difference (u : L →ₗ[K] K) (hu : u 1 = 1) (x y : D) :
    hj.part u ((x - j (hj.part u x)) * (y - j (hj.part u y))) =
      hj.part u (x * y) - hj.part u x * hj.part u y := by
  rw [sub_mul, mul_sub, map_sub, map_sub, hj.part_mul, mul_comm (j _), hj.part_mul,
    map_sub, hj.part_apply, hu, one_smul, sub_self, zero_mul, sub_zero]

section Actions

variable {R : Type} [CommRing R] [Algebra K R] {G : AffineGroup K R}

def raiseDual (G : AffineGroup K R) (L : Type) [Field L] [Algebra K L] (w : G.Dual) :
    (G.extendField L).Dual :=
  AffineGroup.Dual.ofLin (G.extendField L)
    ((TensorProduct.AlgebraTensorModule.rid K L L).toLinearMap.comp (w.lin.baseChange L))

theorem lower_raise (u : L →ₗ[K] K) (w : G.Dual) :
    G.lowerDual L u (raiseDual G L w) = u 1 • w := by
  apply Dual.ext
  intro a
  rw [G.lowerDual_apply L u _ a, Dual.lin_smul]
  change u ((TensorProduct.AlgebraTensorModule.rid K L L)
    ((w.lin.baseChange L) ((1 : L) ⊗ₜ[K] a))) = u 1 * w.lin a
  rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
    map_smul, smul_eq_mul, mul_comm]

variable (X : G.AlgebraAction A) (Y : (G.extendField L).AlgebraAction B)
  (U : G.AlgebraAction C) (V : (G.extendField L).AlgebraAction D)
  (hXY : ∀ u v x, hi.part u (Y.rep.action v (i x)) = X.rep.action (G.lowerDual L u v) x)
  (hUV : ∀ u v x, hj.part u (V.rep.action v (j x)) = U.rep.action (G.lowerDual L u v) x)

include hXY in
theorem action_raise (w : G.Dual) (x : A) :
    Y.rep.action (raiseDual G L w) (i x) = i (X.rep.action w x) := by
  apply hi.part_separates
  intro u
  rw [hXY, lower_raise, map_smul, hi.part_apply]
  rfl

include hXY in
theorem part_raise (u : L →ₗ[K] K) (w : G.Dual) (x : B) :
    hi.part u (Y.rep.action (raiseDual G L w) x) = X.rep.action w (hi.part u x) := by
  obtain ⟨S, hs⟩ := hi.expand x
  rw [← hs, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, action_raise hi X Y hXY, hi.part_smul, hi.part_smul, map_smul]

include hXY hUV in
theorem linearExtension_action (a : A →ₗ[K] C)
    (ha : ∀ w x, U.rep.action w (a x) = a (X.rep.action w x))
    (v : (G.extendField L).Dual) (x : B) :
    V.rep.action v (linearExtension hi hj a x) =
      linearExtension hi hj a (Y.rep.action v x) := by
  have hb (z : A) : V.rep.action v (linearExtension hi hj a (i z)) =
      linearExtension hi hj a (Y.rep.action v (i z)) := by
    apply hj.part_separates
    intro u
    rw [linearExtension_base, hUV, part_linearExtension, hXY, ha]
  obtain ⟨S, hs⟩ := hi.expand x
  rw [← hs, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [map_smul, map_smul, hb, map_smul, map_smul]

include hXY hUV in
theorem average_action (u : L →ₗ[K] K) (φ : B ≃ₐ[L] D)
    (hφ : ∀ v x, V.rep.action v (φ x) = φ (Y.rep.action v x))
    (v : (G.extendField L).Dual) (x : B) :
    V.rep.action v (average hi hj u φ x) = average hi hj u φ (Y.rep.action v x) := by
  apply linearExtension_action hi hj X Y U V hXY hUV _ _ v x
  intro w z
  change U.rep.action w (hj.part u (φ (i z))) = hj.part u (φ (i (X.rep.action w z)))
  rw [← part_raise hj U V hUV, hφ, action_raise hi X Y hXY]

end Actions

end
end PhaseTwo
