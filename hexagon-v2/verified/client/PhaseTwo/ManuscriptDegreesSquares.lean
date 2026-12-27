import PhaseTwo.ManuscriptDegreesParameters
import PhaseTwo.ManuscriptDegreesGeneral

/-! # Every linear normalization gives quadratic parameters in the intermediate ring -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Generic
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Normalize
open CharTwo.Extension2C.PoincareAlgebra MvPolynomial

variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {H : ℤ → S → Prop} (L : Grading (algebraMap K S) H)
    {ι σ : Type} [Fintype ι] [Fintype σ] {v : ι → S} {ℓ : σ → S}

theorem square_system [CharP K 2] [IsAlgClosed K]
    {R : Type} [CommRing R] [Algebra K R] {HR : ℤ → R → Prop}
    (j : R →ₐ[K] S) (hj : Function.Injective j)
    (hg : ∀ q x, HR q x ↔ H q (j x))
    (hsq : ∀ s : S, ∃ a : R, j a = s ^ 2)
    (hℓ : Normalized (L.part 1) ℓ) :
    ∃ x : σ → R, (∀ i, j (x i) = ℓ i ^ 2) ∧ System K HR 2 x := by
  choose x hx using fun i : σ => hsq (ℓ i)
  have hcomp : j.comp (aeval (R := K) x) = aeval (R := K) (fun i => ℓ i ^ 2) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [hx i]
  have ht : System K H 2 (fun i => ℓ i ^ 2) :=
    Rational.power_system L (n := 1) (x := ℓ) ⟨by decide,hℓ.1,hℓ.2.1,hℓ.2.2⟩ 1
  refine ⟨x,hx,by decide,fun i => (hg _ _).mpr ?_,?_,?_⟩
  · rw [hx i]
    exact ht.degree _
  · intro f g he
    apply ht.injective
    rw [← hcomp]
    exact congrArg j he
  let ar : Algebra (MvPolynomial σ K) R := (aeval (R := K) x).toRingHom.toAlgebra
  let as' : Algebra (MvPolynomial σ K) S :=
    (aeval (R := K) (fun i => ℓ i ^ 2)).toRingHom.toAlgebra
  let : Module.Finite (MvPolynomial σ K) S := RingHom.finite_algebraMap.mp ht.finite
  let j' : R →ₗ[MvPolynomial σ K] S := {
    toFun := j
    map_add' := map_add j
    map_smul' := fun f r => by
      change j (aeval x f * r) = aeval (fun i => ℓ i ^ 2) f * j r
      rw [map_mul,← AlgHom.comp_apply,hcomp] }
  let : IsNoetherian (MvPolynomial σ K) S := isNoetherian_of_isNoetherianRing_of_finite _ _
  exact RingHom.finite_algebraMap.mpr (Module.Finite.of_injective j' hj)

end Generic

end
end PhaseTwo.ManuscriptDegrees
