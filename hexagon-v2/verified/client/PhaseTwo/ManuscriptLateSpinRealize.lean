import PhaseTwo.ManuscriptLateSpinDetectLie

/-! # Corollaries 12.4 and 12.5, realization of every off-diagonal matrix and radical row -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}

theorem short_lift (w : Space n K) (he : alt = true → w = 0) :
    ∃ x, M.t x = 0 ∧ (∀ a b, M.P x a b = 0) ∧ ∀ a, M.v x a = w a := by
  by_cases h : alt = true
  · rw [he h]
    exact ⟨0,map_zero _,by simp [P],by simp [v]⟩
  choose u hu hv using M.short_unit (Bool.eq_false_iff.mpr h)
  refine ⟨∑ i, w i • u i,?_,fun a b => ?_,fun a => ?_⟩
  · have ht (i) := M.t_zero (hu i) (M.c.weight_ne i)
    simp [ht]
  · rw [P,map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact M.short_P (scaled (hu i) _) _ _
  rw [v,map_sum,Finset.sum_eq_single_of_mem a (Finset.mem_univ a),map_smul]
  · change w a • M.v (u a) a = _
    rw [hv,smul_eq_mul,mul_one]
  intro i _ hi
  exact (M.short_entry (scaled (hu i) _) _).trans (ite_eq_right hi)

def upper (p : Form n K) (a b : Slot n) := if a.1 < b.1 then p a b else 0

def single (p : Form n K) (a b i j : Slot n) := if a = i ∧ b = j then upper p a b else 0

theorem pair_lift (p : Form n K) (a b : Slot n) :
    ∃ x, M.t x = 0 ∧ (∀ i, M.v x i = 0) ∧
      ∀ i j, M.P x i j = single p a b i j + single p a b j i := by
  by_cases h : a.1 < b.1
  case neg => exact ⟨0,map_zero _,by simp [v],by simp [P,single,upper,h]⟩
  obtain ⟨x,hx,hp⟩ := M.long_unit h.ne
  have hw := scaled hx (p a b)
  refine ⟨_,M.t_zero hw (M.c.long_nonzero h.ne),M.long_v hw h.ne,fun i j => ?_⟩
  rw [M.long_entry hw h.ne,M.P_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,hp,mul_one,
    single,single,upper,ite_eq_left h]
  split_ifs <;> grind

omit [CharP K 2] [IsAlgClosed K] in
theorem sum_single (p : Form n K) (i j : Slot n) : ∑ a, ∑ b, single p a b i j = upper p i j := by
  simp [single,ite_and]

theorem long_lift (p : Form n K) :
    ∃ x, M.t x = 0 ∧ (∀ i, M.v x i = 0) ∧
      ∀ i j, M.P x i j = upper p i j + upper p j i := by
  choose u ht hv hp using M.pair_lift p
  refine ⟨∑ a, ∑ b, u a b,by simp [ht],fun i => ?_,fun i j => ?_⟩
  · unfold v at *
    simp [hv]
  unfold P at *
  simp only [map_sum,hp,Finset.sum_add_distrib,sum_single]

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
