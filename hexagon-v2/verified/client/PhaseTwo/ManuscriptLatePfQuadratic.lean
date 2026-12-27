import PhaseTwo.ManuscriptLatePfProjection

/-! # Corollary 12.2, removing the possible quadratic scalar summand -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable [CharP K 2]

def small (q : Eqn n) : Prop := structural q ∨ degree q < 2

theorem degree_structural {q : Eqn n} (hq : structural q) : degree q = 2 := by
  cases q with
  | vec _ | mat _ _ _ => rfl
  | coeff _ _ _ => exact False.elim hq

theorem project_two {F : Eqn n → Prop} {q : Eqn n} (hq : structural q)
    (hm : equation K q ∈ ideal K F) :
    ∃ c : K, equation K q - MvPolynomial.C c * spPfaffCoeff K n 2 ∈
      ideal K (fun t => F t ∧ small t) := by
  let J := ideal K (fun t => F t ∧ small t)
  have he : piece 2 (equation K q) = equation K q :=
    (degree_structural hq) ▸ piece_self q
  rw [← he]
  apply project 2 _ _ hm
  intro t ht x
  rw [piece_mul]
  by_cases ht' : small t
  · refine ⟨0,?_⟩
    rw [map_zero,zero_mul,sub_zero]
    split
    · exact J.mul_mem_left _ (member (F := fun t => F t ∧ small t) ⟨ht,ht'⟩)
    exact J.zero_mem
  split
  · rename_i hd
    have hd' : degree t = 2 :=
      le_antisymm hd (le_of_not_gt fun h => ht' (.inr h))
    have hv : equation K t = spPfaffCoeff K n 2 := by
      cases t with
      | vec _ | mat _ _ _ => exact False.elim (ht' (.inl trivial))
      | coeff s _ hs =>
        change s = 2 at hd'
        subst s
        exact (generic_coeff hs).symm
    obtain ⟨c,hc⟩ := constant x
    refine ⟨c,?_⟩
    rw [hd',Nat.sub_self,hc,hv,sub_self]
    exact J.zero_mem
  exact ⟨0,by rw [map_zero,zero_mul,sub_zero]; exact J.zero_mem⟩

theorem remove_scalar (hn : 3 ≤ n) {F : Eqn n → Prop} {q : Eqn n} (hq : structural q)
    (hm : equation K q ∈ ideal K F) :
    equation K q ∈ ideal K (fun t => F t ∧ small t) := by
  obtain ⟨c,hc⟩ := project_two hq hm
  by_cases hz : c = 0
  · rwa [hz,map_zero,zero_mul,sub_zero] at hc
  have hl : ideal K (fun t => F t ∧ small t) ≤ before K n 2 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact before_mem t ht.2
  have he := (before K n 2).sub_mem (before_mem q (.inl hq)) (hl hc)
  rw [sub_sub_cancel] at he
  have hf := (before K n 2).mul_mem_left (MvPolynomial.C c⁻¹) he
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul] at hf
  exact False.elim (sp_2n_minimal_scalar_independent (K := K) n 1 (by omega) hf)

theorem separate (hn : 3 ≤ n) {F : Eqn n → Prop} {q : Eqn n} (hq : structural q)
    {P : Mat n K} {v : Letter n → K} (h : Alternating P)
    (hf : scalar P 1 = 0) (hg : expr P v q ≠ 0)
    (hk : ∀ t, F t → structural t → expr P v t = 0) :
    equation K q ∉ ideal K F := by
  intro hm
  have hc : ideal K (fun t => F t ∧ small t) ≤ RingHom.ker (evaluation K P v).toRingHom := by
    rw [family_test]
    rintro t ⟨ht,hs⟩
    change evaluation K P v (equation K t) = 0
    rw [eval_eqn h]
    rcases hs with hs|hs
    · exact hk t ht hs
    cases t with
    | vec _ | mat _ _ _ => exact hk _ ht trivial
    | coeff s hp _ =>
      change s < 2 at hs
      have : s = 1 := by omega
      subst s
      exact hf
  have hl := hc (remove_scalar hn hq hm)
  rw [RingHom.mem_ker] at hl
  exact hg ((eval_eqn h v q (K := K)).symm.trans hl)

end
end PhaseTwo.ManuscriptLate.Pf
