import PhaseTwo.ManuscriptVolumeCover
import PhaseTwo.ManuscriptVolumeDet
import PhaseTwo.DefectGoodNormalization

/-!
# The orbit Jacobian in tangent directions modulo the infinitesimal stabilizer
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Cartier PhaseTwo.DefectGood
open scoped Matrix

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {H : Subgroup (G.Point K)} {C : Submodule K G.lie}
    [Fintype ι] {v : ι → G.lie}

/-- Matrix of a transformation on the tangent quotient in the given directions. -/
def Represents (C : Submodule K G.lie) (v w : ι → G.lie) (M : Matrix ι ι K) : Prop :=
  ∀ j, w j - ∑ i, M i j • v i ∈ C

def coordinates (H : Subgroup (G.Point K)) (C : Submodule K G.lie)
    (v : ι → G.lie) (i : ι) : stationary H C →ₗ[K] A :=
  (field G (v i)).comp (stationary H C).val.toLinearMap

abbrev jac (v : ι → G.lie) (x : ι → stationary H C) :=
  (gradient (coordinates H C v) x).det

theorem Represents.action {w : ι → G.lie} {M : Matrix ι ι K} (h : Represents C v w M)
    (x : ι → stationary H C) :
    gradient (coordinates H C w) x =
      gradient (coordinates H C v) x * (algebraMap K A).mapMatrix M := by
  ext i j
  have hh := (x i).property.2 _ (h j)
  rw [map_sub,map_sum,LinearMap.sub_apply,LinearMap.sum_apply,sub_eq_zero] at hh
  change field G (w j) (x i).val = _
  rw [hh,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  change field G (M l j • v l) (x i).val = field G (v l) (x i).val * algebraMap K A (M l j)
  rw [map_smul,LinearMap.smul_apply,Algebra.smul_def,mul_comm]

theorem Represents.det {w : ι → G.lie} {M : Matrix ι ι K} (h : Represents C v w M)
    (x : ι → stationary H C) : jac w x = M.det • jac v x := by
  rw [jac,h.action,Matrix.det_mul,← RingHom.map_det,Algebra.smul_def,mul_comm]

end
end PhaseTwo.ManuscriptVolume
