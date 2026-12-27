import SpinCliffordComparison
import PhaseTwo.ChartVelocity

/-!
# The differential of the scalar kernel and its dual Clifford coordinate
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

open Chart (step step_res step_injective step_surjective)
open Residual (dual_slope dual_map dual_zero)
open DualTest (slope epsilon)

private theorem slope_change (u : DualRing K →ₐ[K] DualRing K) (p : DualRing K) :
    slope K K (u p) = slope K K (u (epsilon K)) * slope K K p := by
  have hz (x : K) : slope K K (algebraMap K (DualRing K) x) = 0 := Chart.scalar_vel x
  conv => lhs; rw [dual_expand p]
  rw [map_add,map_mul,u.commutes,u.commutes,map_add,hz,zero_add,DualTest.slope_mul,
    hz,mul_zero,zero_add,AlgHom.commutes,Algebra.algebraMap_self_apply,mul_comm]

variable [CharP K 2] {π : G.Hom (special K n alt)}

namespace Axis
variable (a : Axis π)

theorem scalar_jet : ∃ v : G.lie, step v = a.point (unitJet K) (unitJet_sq K) := by
  apply step_surjective
  rw [a.natural]
  simp only [show Chart.res K (unitJet K) = 1 from unitJet_origin K]
  exact a.one _

def line : G.lie := a.scalar_jet.choose

theorem line_step : step a.line = a.point (unitJet K) (unitJet_sq K) :=
  a.scalar_jet.choose_spec

theorem line_killed : π.tangent a.line = 0 := by
  apply step_injective
  rw [step,step,dual_zero,← dual_map]
  change π.point (step a.line) = 1
  rw [a.line_step,a.killed]

theorem kernel_line (x : G.lie) :
    π.tangent x = 0 ↔ ∃ c : K, x = c • a.line := by
  constructor
  · intro hx
    have hk : π.point (step x) = 1 := by rw [step,dual_map,hx,dual_zero]
    obtain ⟨r,hr,he⟩ := (a.kernel _).mp hk
    let u := specialize K (r-1) (deviation K hr)
    have hu : u (unitJet K) = r := by
      rw [unitJet,map_add,map_one,specialize_epsilon,add_comm,sub_add_cancel]
    have hs : Point.extend u (step a.line) = step x := by
      rw [a.line_step,a.natural]
      simp only [hu]
      exact he
    refine ⟨slope K K (u (epsilon K)),?_⟩
    apply Subtype.ext
    apply Dual.ext
    intro b
    change x.val.lin b = slope K K (u (epsilon K)) * a.line.val.lin b
    rw [← dual_slope,← dual_slope a.line]
    change slope K K ((step x).eval b) = _ * slope K K ((step a.line).eval b)
    rw [← hs]
    exact slope_change u ((step a.line).eval b)
  rintro ⟨c,rfl⟩
  rw [map_smul,a.line_killed,smul_zero]

end Axis

namespace Identification
variable {a : Axis π} (e : Identification a)

/-- The coefficient of the empty subset on the spinor representation. -/
def entry : A := coord (e.equiv A G.generic) (fun _ => false) (fun _ => false)

theorem entry_axis {r : R} (hr : r^2 = 1) : (a.point r hr).eval e.entry = r := by
  let i : Bits n := fun _ => false
  have hm : (coord (e.equiv A G.generic)).map (a.point r hr).eval =
      coord (e.equiv R (a.point r hr)) := by
    rw [← coord_transport,← e.natural]
    rfl
  change ((coord (e.equiv A G.generic)).map (a.point r hr).eval) i i = r
  rw [hm]
  change (e.equiv R (a.point r hr)).val.val false false i i = r
  rw [e.scalar]
  change (algebraMap R (Blocks n R) r) false false i i = r
  rw [Algebra.algebraMap_eq_smul_one,Matrix.smul_apply,Matrix.one_apply_eq,
    Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]

def functional : Module.Dual K G.lie := G.jetCovector e.entry

theorem functional_line : e.functional a.line = 1 := by
  rw [functional,jetCovector_apply,← dual_slope]
  change slope K K ((step a.line).eval e.entry) = 1
  rw [a.line_step,e.entry_axis,unitJet,map_add,show slope K K 1 = 0 from Chart.vel_one,
    epsilon_slope,zero_add]

include e in
theorem line_ne_zero : a.line ≠ 0 := by
  intro h
  have he := e.functional_line
  rw [h,map_zero] at he
  exact zero_ne_one he

end Identification

#print axioms Axis.kernel_line
#print axioms Identification.functional_line

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
