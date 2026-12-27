import PhaseTwo.OrbitFieldStabilizerModel

/-! # Equality of involution orbit ideals detects geometric conjugacy -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem common [IsDomain A] {B : Type} [CommRing B] [Algebra K B] (X : G.AlgebraAction B)
    (p q : B →ₐ[K] K) (h : Orbit.ideal X p = Orbit.ideal X q) :
    ∃ g h : G.Point K, g.eval.comp (X.orbitAt p) = h.eval.comp (X.orbitAt q) := by
  let I := Orbit.ideal X p
  let f : (B ⧸ I) →ₐ[K] A := Ideal.Quotient.liftₐ I (X.orbitAt p) (fun _ hy => hy)
  let k : (B ⧸ I) →ₐ[K] A := Ideal.Quotient.liftₐ I (X.orbitAt q)
    (fun _ hy => (le_of_eq h) hy)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hk : Function.Injective k := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((le_of_eq h.symm) hx)
  let : IsDomain (B ⧸ I) := Function.Injective.isDomain _ hf
  obtain ⟨x,y,he⟩ := Vertex.common_point f k hf hk
  exact ⟨⟨x⟩,⟨y⟩,AlgHom.ext fun b => DFunLike.congr_fun he (Ideal.Quotient.mk I b)⟩

variable [CharP K 2] (red : G.Reductive)

theorem group_conjugate (q r : Invol G)
    (h : Orbit.ideal (G.involutionAction red.smooth) (involutionEval q.val q.property) =
      Orbit.ideal (G.involutionAction red.smooth) (involutionEval r.val r.property)) :
    IsConj q.val r.val := by
  let := red.domain
  obtain ⟨g,k,he⟩ := common _ _ _ h
  have hc : g * q.val * g⁻¹ = k * r.val * k⁻¹ := by
    apply Point.ext
    change (g * base K q.val * g⁻¹).eval = (k * base K r.val * k⁻¹).eval
    rw [← involution_orbit_test q.val q.property red.smooth,
      ← involution_orbit_test r.val r.property red.smooth,he]
  apply isConj_iff.mpr
  refine ⟨k⁻¹*g,?_⟩
  rw [mul_inv_rev,inv_inv,mul_assoc k⁻¹ g,← mul_assoc, mul_assoc k⁻¹ (g * q.val),hc]
  group

end
end PhaseTwo.OrbitFieldStabilizer

