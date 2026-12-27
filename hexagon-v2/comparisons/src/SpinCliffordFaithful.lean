import SpinCliffordObstruction
import SpinCliffordLabels

/-!
# The normalized lift carries the vector kernel identically onto the Clifford scalars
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

variable [CharP K 2] {π : G.Hom (special K n alt)}

namespace Model
variable (m : Model π)

theorem descend (hπ : CentralIsogeny π)
    (h : ∀ {T : Type} [CommRing T] [Algebra K T] (z : G.Point T), π.point z = 1 → m.rep T z = 1)
    (y : (special K n alt).Point R) :
    ∃ Q : Mat n R, Realizes Q (toMatrix y) := by
  let P := m.rep A G.generic
  have hv (i j : Bits n) : ∃ b, π.pull b = P i j := by
    apply (hπ.rightInvariants_eq _).mpr
    intro T _ _ x z hz
    have he : P.map (x*z).eval = P.map x.eval := by
      rw [show P = m.rep A G.generic from rfl,m.at_point,m.at_point,map_mul,h z hz,mul_one]
    exact congrArg (fun M : Mat n T => M i j) he
  choose b hb using hv
  let Q : Mat n (SpecialCoord K n alt) := Matrix.of b
  have he : Q.map π.pull = P := Matrix.ext hb
  have hr : Realizes Q (toMatrix (special K n alt).generic) := by
    apply realizes_of_injective π.pull.toRingHom hπ.pull_injective
    change Realizes (Q.map π.pull) _
    rw [he]
    exact m.realizes G.generic
  exact ⟨_,hr.map y.eval.toRingHom⟩

variable [IsAlgClosed K] (a : Axis π) (hπ : CentralIsogeny π)
  (hn : 0 < n) (hs : (special K n alt).Smooth) (hf : Full K n alt)
include hπ hn hs hf

theorem on_axis {r : R} (hr : r^2 = 1) : m.rep R (a.point r hr) = r • (1 : Mat n R) := by
  rcases a.dichotomy m with h|h
  · obtain ⟨y,hy⟩ := special_obstruction hn hs hf
    obtain ⟨Q,hQ⟩ := m.descend hπ h y
    exact (hy Q hQ).elim
  exact h hr

include a in
theorem injective : Function.Injective (m.rep R) := by
  have kernel {x : G.Point R} (hx : m.rep R x = 1) : x = 1 := by
    rcases subsingleton_or_nontrivial R with h|h
    · exact trivial_point x
    let := charP_of_injective_algebraMap (algebraMap K R).injective 2
    have h₁ := m.realizes x
    rw [hx] at h₁
    have hp : π.point x = 1 := toMatrix_injective
      ((h₁.unique_action Realizes.one).trans (map_one _).symm)
    obtain ⟨r,hr,rfl⟩ := (a.kernel x).mp hp
    have he : r = 1 := scalar_injective _ _
      ((m.on_axis a hπ hn hs hf hr).symm.trans (hx.trans (one_smul _ _).symm))
    subst r
    exact a.one _
  intro x y h
  have he : m.rep R (x*y⁻¹) = 1 := by rw [map_mul,h,← map_mul,mul_inv_cancel,map_one]
  exact mul_inv_eq_one.mp (kernel he)

#print axioms on_axis
#print axioms injective
end Model

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
