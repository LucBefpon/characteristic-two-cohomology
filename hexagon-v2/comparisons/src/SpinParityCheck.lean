import SpinOrthogonalTest

/-!
# A determinant-one reflection outside the even special group
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open Clifford
variable {i j : Fin n} {b c : Bool}

attribute [local instance] finite
variable [CharP K 2] [IsAlgClosed K] (K)

/-- A single hyperbolic symmetry has odd Clifford parity. -/
theorem even_counterexample (hn : 2 ≤ n) :
    ∃ g : End n true K, SO.Orthogonal g ∧ g.det = 1 ∧
      ¬ ∃ x : (special K n true).Point K, toMatrix x = g := by
  let i : Fin n := ⟨0,by omega⟩
  let v := plane true i (1 : K)
  have h := mirror_realizes v (plane_norm i 1)
  refine ⟨_,h.orthogonal,det_field h.orthogonal,?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨hit,red⟩ := isogeny K (n := n) (alt := true) (by omega) (fun _ => hn)
  obtain ⟨z,rfl⟩ := hit.point_surjective y
  have hc := (linear K n true).realizes z
  rw [hy] at hc
  have he := (linear K n true).degree red z
  rw [hc.unique h,even_test,← delta_zero_iff,delta_phi] at he
  have hh := h.left
  rw [he,mul_zero] at hh
  exact zero_ne_one hh

#print axioms even_counterexample

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
