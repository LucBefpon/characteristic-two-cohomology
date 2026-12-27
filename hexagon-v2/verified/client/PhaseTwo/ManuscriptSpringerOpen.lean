import PhaseTwo.ManuscriptSpringerConjugation

/-!
# The full-rank locus is open, and contains a dense conjugacy class
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open OrbitRank

theorem nonsingular {x : A →ₐ[K] K} (D : Fin r → Derivation K A A)
    (h : x (Jacobian χ D).det ≠ 0) : FullRank χ x := by
  let M := (Jacobian χ D).map x
  have hu : IsUnit M.det := by
    apply isUnit_iff_ne_zero.mpr
    change x.toRingHom _ ≠ 0 at h
    rw [RingHom.map_det] at h
    exact h
  intro c
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hu
  let b := a • M.adjugate.mulVec c
  have he : M.mulVec b = c := by
    rw [show b = _ from rfl,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
      Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul,mul_comm,ha,one_smul]
  let v (j : Fin r) : tangentSpace x :=
    ⟨x.toLinearMap.comp (D j).toLinearMap,by
      intro u w
      change x (D j (u*w)) = _
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
      rfl⟩
  refine ⟨∑ j, b j • v j,fun i => ?_⟩
  rw [Submodule.coe_sum,LinearMap.sum_apply]
  refine Eq.trans ?_ (congrFun he i)
  change (∑ j, b j * x (D j (χ i))) = ∑ j, x (D j (χ i)) * b j
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem full_dense [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A]
    (he : Ideal.span (Set.range χ) = traceIdeal G)
    {x : G.Point K} (hx : Power p x) (hd : Incidence.Dense p x)
    (h : ∃ y : G.Point K, Power p y ∧ FullRank χ y.eval) : FullRank χ x.eval := by
  obtain ⟨y,hy,hr⟩ := h
  obtain ⟨D,hD⟩ := invertible_jacobian G hr
  by_contra hn
  apply one_ne_zero (hD.symm.trans (hd _ (level _ 0) ?_ y hy))
  intro g
  change (g*x*g⁻¹).eval _ = 0
  by_contra hne
  apply hn
  have hh := full_conj he (traces_conj hx.trace g) (nonsingular D hne) g⁻¹
  simpa [mul_assoc] using hh

end
end PhaseTwo.ManuscriptSpringer
