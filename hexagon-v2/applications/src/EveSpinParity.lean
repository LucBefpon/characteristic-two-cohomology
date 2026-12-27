import EveSpinSigned

/-! The parity restriction is necessary. A swap of one pair adds 1 to the
Clifford parity element. A Spin element in even dimension must commute with it. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}

theorem swap_parity {a : Axis π} (E : Identification a) (hr : r ≤ n)
    {g : G.Point K} (hg : Swaps r (toMatrix (π.point g))) (ha : alt = true) :
    Even r := by
  subst alt
  let z := E.equiv K g
  let P := coord z
  have h (i : Fin n) (b : Bool) :
      P * gamma K i b = gamma K i (turn r i b) * P := by
    have q := (acts_iff (coord_diag z) _ _).mp (E.action g (slot K true i b))
    rw [hg,phi_slot,phi_slot] at q
    have eq := congrArg (· * coord z) q
    rw [mul_assoc _ (rev _),coord_left,mul_one] at eq
    exact eq
  have step (i : Fin n) :
      P * (gamma K i false * gamma K i true) =
       gamma K i false * gamma K i true * P + (if i.val < r then P else 0) := by
    rw [← mul_assoc,h,mul_assoc,h,← mul_assoc]
    by_cases hi : i.val < r
    · have hh : gamma K i false * gamma K i true + gamma K i true * gamma K i false = 1 :=
        (operators n K).cross i false
      have he : gamma K i true * gamma K i false = gamma K i false * gamma K i true + 1 := by
        rw [← hh,← add_assoc,Clifford.twice K,zero_add]
      rw [turn,turn,ite_eq_left hi,ite_eq_left hi,ite_eq_left hi]
      change gamma K i true * gamma K i false * P = _
      rw [he,add_mul,one_mul]
    simp [turn,hi]
  have he : P * parity n K = parity n K * P + r • P := by
    rw [parity,Finset.mul_sum,Finset.sum_mul]
    simp only [step,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const]
    rw [show (Finset.univ.filter (fun i : Fin n => i.val < r)).card = r from initial_card hr]
  have hc : parity n K * P = P * parity n K := ((pair_criterion _).mp (coord_mem z) rfl).eq
  rw [hc] at he
  have hz : r • P = 0 := by exact (add_eq_left.mp he.symm)
  rcases Nat.even_or_odd r with h'|⟨k,hk⟩
  · exact h'
  rw [hk,two_mul,add_smul,add_smul,one_smul,Clifford.twice K,zero_add] at hz
  have hu : rev P * P = 1 := coord_left z
  rw [hz,mul_zero] at hu
  exact (zero_ne_one hu).elim

variable [IsAlgClosed K]

theorem swaps_iff [Algebra.FiniteType K A] {a : Axis π} (E : Identification a) (hπ : CentralIsogeny π)
    (hr : r ≤ n) : (∃ g : G.Point K, Swaps r (toMatrix (π.point g))) ↔
      (alt = true → Even r) := by
  constructor
  · rintro ⟨g,hg⟩
    exact swap_parity E hr hg
  intro he
  obtain ⟨x,hx⟩ := special_swaps (K := K) hr he
  obtain ⟨g,rfl⟩ := hπ.point_surjective x
  exact ⟨g,hx⟩

omit [IsAlgClosed K] [CharP K 2] in
theorem even_singleton (K : Type) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    printed K n 1 true = 0 := by
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp (indices_length hn)
  rw [printed,hi,blocks,rad]
  apply Matrix.mulVec_injective
  funext v
  rw [wedge_apply,Matrix.zero_mulVec]
  have h : B v (0 : Space n true K) = 0 := by rw [B_comm]; exact B_rad v
  rw [h,zero_smul,smul_zero,zero_add]

#print axioms swap_parity
#print axioms swaps_iff
#print axioms even_singleton
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
