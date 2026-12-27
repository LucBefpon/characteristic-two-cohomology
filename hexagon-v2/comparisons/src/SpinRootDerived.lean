import SpinRootExchange
import SpinDirectCover
import SpinSymplecticCentral

/-!
# Coroot words in the derived group on arbitrary test rings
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

open scoped commutatorElement
open PhaseTwo.ManuscriptLate.SpinComparison.Symplectic (choose_scale)
attribute [local instance] finite special_finite
variable {X : Type} [Group X] {ρ : X →* Mat n R}

def Hit (ρ : X →* Mat n R) (H : Subgroup X) (P : Mat n R) := ∃ x ∈ H, ρ x = P

namespace Hit
variable {H : Subgroup X} {P Q M : Mat n R}

theorem mul (x : Hit ρ H P) (y : Hit ρ H Q) : Hit ρ H (P*Q) := by
  obtain ⟨x,hx,rfl⟩ := x
  obtain ⟨y,hy,rfl⟩ := y
  exact ⟨x*y,H.mul_mem hx hy,map_mul _ _ _⟩

theorem ratio (x : Hit ρ H P) (y : Hit ρ H Q) (e : P = M * Q) : Hit ρ H M := by
  obtain ⟨x,hx,rfl⟩ := x
  obtain ⟨y,hy,rfl⟩ := y
  exact ⟨x*y⁻¹,H.mul_mem hx (H.inv_mem hy),by rw [map_mul,e,mul_assoc,← map_mul,
    mul_inv_cancel,map_one,mul_one]⟩

theorem coroot [CharP R 2] (h : i ≠ j)
    (hU : ∀ b c s, Hit ρ H (root i j b c s)) (b c : Bool) (r : Rˣ) :
    Hit ρ H (Matrix.diagonal (fun x => (factor i j b c r x).val)) := by
  have w (t : Rˣ) : Hit ρ H (exchange i j b c t) :=
    (hU _ _ _).mul ((hU _ _ _).mul (hU _ _ _))
  exact (w _).ratio (w _) (exchange_scaled h b c r)
end Hit

variable [CharP K 2] [IsAlgClosed K]
variable (K) (alt)

theorem root_points [CharP R 2] (h : i ≠ j) (b c : Bool) (s : R) :
    Hit ((linear K n alt).rep R) ⊤ (root i j b c s) := by
  have hn : 0 < n := by omega
  have he : alt = true → 2 ≤ n := by omega
  have hs : (special K n alt).Smooth := (reductive K hn he).smooth
  obtain ⟨g,hg⟩ := root_realizes alt h b c s
  obtain ⟨y,rfl⟩ := realizes_special hg ((pair_criterion _).mp (root_member alt _ _ _ _ _))
    hs (full K n alt)
  obtain ⟨x,hx⟩ := (linear K n alt).realizes_range (axis K hn he) (isogeny K hn he).1
    hn hs (full K n alt) _ y hg
  exact ⟨x,Subgroup.mem_top _,hx⟩

theorem root_word [CharP R 2] (h : i ≠ j) (b c : Bool) (s : R) :
    Hit ((linear K n alt).rep R) (_root_.commutator _) (root i j b c s) := by
  obtain ⟨r,_,hr,_⟩ := choose_scale K
  let u := Units.map (algebraMap K R).toMonoidHom r
  let a := r.val^2-1
  let t := algebraMap K R a⁻¹ * s
  have ht : u.val^2 * t = s+t := by
    rw [← sub_eq_iff_eq_add,← sub_one_mul]
    have he : u.val^2 - 1 = algebraMap K R a := by
      rw [show a = _ - _ from rfl,map_sub,map_pow,map_one]
      rfl
    rw [he,show t = _ * _ from rfl,← mul_assoc,← map_mul,
      mul_inv_cancel₀ (sub_ne_zero.mpr hr),map_one,one_mul]
  obtain ⟨y,_,hy⟩ := Hit.coroot h (root_points alt K h) b c u
  obtain ⟨x,_,hx⟩ := root_points alt K h b c t
  obtain ⟨z,_,hz⟩ := root_points alt K h b c s
  have ha : y*x = z*x*y := by
    apply faithful
    rw [map_mul,map_mul,map_mul,hx,hy,hz,root_add h,← ht]
    exact factor_scale h b c u t
  refine ⟨⁅y,x⁆,Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),?_⟩
  rw [commutatorElement_def,ha,mul_inv_cancel_right,mul_inv_cancel_right,hz]

theorem diagonal_word [CharP R 2] (h : i ≠ j) (b c : Bool) (r : Rˣ) :
    Hit ((linear K n alt).rep R) (_root_.commutator _)
      (Matrix.diagonal (fun x => (factor i j b c r x).val)) :=
  Hit.coroot h (root_word alt K h) b c r

#print axioms diagonal_word

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
