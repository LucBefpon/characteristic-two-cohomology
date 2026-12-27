import PhaseTwo.OrbitFieldMarked
import PhaseTwo.KernelField
import PhaseTwo.CReviewStabilizer

/-! # Orbit differentials and stabilizers pass to closure models without point density -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {p : B →ₐ[K] K}
    {Y : G.AlgebraAction C} {q : C →ₐ[K] K}
    {π : B →ₐ[K] C} (m : Orbit.Model X p Y q π)
include m

theorem model_compare :
    (Y.orbitAt q).comp π = X.orbitAt p := by
  unfold orbitAt
  rw [m.equiv,AlgHom.comp_assoc,show q.comp π = p from AlgHom.ext m.base]

theorem model_stabilizer : (Y.schemeStabilizer q).ideal = (X.schemeStabilizer p).ideal := by
  apply congrArg (Ideal.span : Set A → Ideal A)
  apply Set.ext
  intro a
  have he (x : B) : Y.orbitAt q (π x) = X.orbitAt p x := DFunLike.congr_fun (model_compare m) x
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨x,rfl⟩ := m.onto b
    exact ⟨x,by simp only [he,m.base]⟩
  rintro ⟨x,rfl⟩
  exact ⟨π x,by simp only [he,m.base]⟩

theorem model_kernel : (Y.orbitDifferential q).ker = (X.orbitDifferential p).ker := by
  apply Submodule.ext
  intro v
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  have he (x : B) : Y.orbitDifferential q v (π x) = X.orbitDifferential p v x := by
    rw [Y.orbitDifferential_inverse,X.orbitDifferential_inverse,← AlgHom.comp_apply (Y.orbitAt q) π,model_compare m]
  constructor
  · intro hz
    exact LinearMap.ext fun x => by rw [← he,hz]; rfl
  intro hz
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := m.onto y
  rw [he,hz]
  rfl

theorem model_rank [CharP K 2] [Algebra.FiniteType K A] :
    finrank K (Y.orbitDifferential q).range = finrank K (X.orbitDifferential p).range := by
  let := G.finite_lie
  exact OrbitRank.sameRank (K := K) (V := ↥G.lie) (C := Module.Dual K C) (W := Module.Dual K B)
    (model_kernel m)

theorem model_differential [CharP K 2] [Algebra.FiniteType K A] (g : G.Point K) :
    finrank K (OrbitRank.differential (Y.orbitAt q) g.eval).range =
      finrank K (X.orbitDifferential p).range :=
  (OrbitRank.differential_group Y q g).trans (model_rank m)

end
end PhaseTwo.OrbitFieldStabilizer

