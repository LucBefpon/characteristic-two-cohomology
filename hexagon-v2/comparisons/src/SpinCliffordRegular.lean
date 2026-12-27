import SpinCliffordAscent

/-!
# Connectedness forces the regular implementer into the even subalgebra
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

theorem at_point (x : G.Point R) : (m.rep A G.generic).map x.eval = m.rep R x :=
  (m.natural x.eval G.generic).symm

theorem delta_point (x : G.Point R) :
    (delta (m.rep A G.generic)).map x.eval = delta (m.rep R x) :=
  (delta_map _ x.eval.toRingHom).trans (congrArg delta (m.at_point x))

theorem unique [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
    (m' : Model π) (x : G.Point R) : m.rep R x = m'.rep R x := by
  have e : m.rep A G.generic = m'.rep A G.generic := by
    apply Matrix.ext
    intro i j
    apply G.separating_of_smooth red.smooth
    intro z
    have h := (m.realizes z).unique (m'.realizes z)
    rw [← m.at_point,← m'.at_point] at h
    exact congrArg (fun a : Mat n K => a i j) h
  rw [← m.at_point,← m'.at_point,e]

variable [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
include red

theorem generic_even (ha : alt = true) : delta (m.rep A G.generic) = 0 := by
  let := red.domain
  let P := m.rep A G.generic
  let o : Bits n := fun _ => false
  have hP (x : G.Point K) (i j : Bits n) : x.eval (P i j) = m.rep K x i j :=
    congrArg (fun a : Mat n K => a i j) (m.at_point x)
  have hD (x : G.Point K) (i j : Bits n) : x.eval (delta P i j) = delta (m.rep K x) i j :=
    congrArg (fun a : Mat n K => a i j) (m.delta_point x)
  have hn : delta P o o - P o o ≠ 0 := by
    intro he
    have h := congrArg (1 : G.Point K).eval he
    rw [map_sub,hD,hP,map_one,map_zero,(delta_zero_iff _).mpr (Commute.one_right _),
      Matrix.zero_apply,Matrix.one_apply_eq,sub_eq_zero] at h
    exact zero_ne_one h
  apply Matrix.ext
  intro i j
  suffices delta P i j * (delta P o o - P o o) = 0 from (mul_eq_zero.mp this).resolve_right hn
  apply G.separating_of_reduced
  intro x
  rw [map_mul,map_sub,hD,hD,hP,map_zero]
  rcases (m.realizes x).parity_cases with ⟨h,_⟩ | ⟨_,h⟩
  · rw [h ha,Matrix.zero_apply,zero_mul]
  rw [h,sub_self,mul_zero]

theorem degree (x : G.Point R) : m.rep R x ∈ pairs n alt R := by
  rcases subsingleton_or_nontrivial R with h|h
  · exact (Subsingleton.elim (0 : Mat n R) (m.rep R x)) ▸ (pairs n alt R).zero_mem
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  apply (pair_criterion _).mpr
  intro ha
  rw [← delta_zero_iff,← m.delta_point,m.generic_even red ha]
  exact map_zero x.eval.toRingHom.mapMatrix

theorem spin_exists (x : G.Point R) : ∃ z : Spin n alt R, coord z = m.rep R x := by
  rcases subsingleton_or_nontrivial R with h|h
  · exact ⟨1,Subsingleton.elim _ _⟩
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  exact (coord_range _).mpr ⟨m.degree red x,_,m.realizes x⟩

def hom (red : G.Reductive) : G.Point R →* Spin n alt R where
  toFun x := (m.spin_exists red x).choose
  map_one' := coord_injective (by rw [(m.spin_exists red 1).choose_spec,map_one,map_one])
  map_mul' x y := coord_injective (by
    rw [(m.spin_exists red (x*y)).choose_spec,map_mul,map_mul,
      (m.spin_exists red x).choose_spec,(m.spin_exists red y).choose_spec])

theorem coord_hom (x : G.Point R) : coord (m.hom red x) = m.rep R x :=
  (m.spin_exists red x).choose_spec

theorem action (x : G.Point R) (v : Space n alt R) :
    (m.hom red x).val * ι v * reversal (m.hom red x).val =
      ι ((toMatrix (π.point x)).mulVec v) := by
  apply (acts_iff (coord_diag _) _ _).mpr
  rw [m.coord_hom]
  exact (m.realizes x).conjugate v

#print axioms degree
#print axioms action
end Model

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
