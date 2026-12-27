import PhaseTwo.ManuscriptDegreesOdd

/-! # Free generators of the self-dual monoid and the least odd degree -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.DegreeTable
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {n : ℕ} {R : CartanSystem n} {ht : HasType d R}
    (red : G.Reductive) (sc : SimplyConnected ht)

def representative (R : CartanSystem n) (i : Fin n) : R.repSet :=
  ⟨min i (R.opp i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rcases le_total i (R.opp i) with h|h
    · rw [min_eq_left h]
      exact h
    rw [min_eq_right h,R.opp_involutive]
    exact h⟩⟩

theorem rep_opp (i : Fin n) : representative R (R.opp i) = representative R i := by
  apply Subtype.ext
  simp only [representative,R.opp_involutive,min_comm]

def constants (R : CartanSystem n) :
    ↥(SimplyConnected.DomSelfDualMonoid R) ≃+ (↥R.repSet → ℕ) where
  toFun c i := c.val i.val
  invFun f := ⟨fun i => f (representative R i),fun i => congrArg f (rep_opp i)⟩
  map_add' _ _ := rfl
  left_inv c := by
    apply Subtype.ext
    funext i
    change c.val (min i (R.opp i)) = c.val i
    rcases le_total i (R.opp i) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h]
    exact c.property i
  right_inv f := by
    funext i
    apply congrArg f
    apply Subtype.ext
    exact min_eq_left (Finset.mem_filter.mp i.property).2

def generators : ↥d.Λ ≃+ (↥R.repSet → ℕ) :=
  (sc.ΛEquiv red).trans (constants R)

theorem generator_formula (x : d.Λ) :
    d.degree x.val = ∑ i : R.repSet, (generators red sc x i : ℤ) * orbitDegree R i.val := by
  let c := sc.ΛEquiv red x
  have h := orbit_sum (R := R) (c := c.val) c.property
  rw [← Finset.sum_coe_sort R.repSet] at h
  refine Eq.trans ?_ h
  rw [sc.degree_eq_weightDegree red]
  apply Finset.sum_congr rfl
  intro j _
  have hj := ((sc.mem_Λ_iff red x.val).mp x.property).2 j
  exact congrArg (· * R.fundDegree j) (Int.toNat_of_nonneg hj).symm

theorem generator_degree (i : R.repSet) :
    d.degree ((generators red sc).symm (Pi.single i 1)).val = orbitDegree R i.val := by
  rw [generator_formula red sc,AddEquiv.apply_symm_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  simp

include red sc

theorem odd_orbit {i : Fin n} (ho : Odd (orbitDegree R i)) :
    R.opp i = i ∧ orbitDegree R i = R.fundDegree i := by
  by_cases hi : R.opp i = i
  · exact ⟨hi,ite_eq_left hi⟩
  rw [orbitDegree,ite_eq_right hi,opp_degree red sc] at ho
  exact False.elim (Int.not_even_iff_odd.mpr ho ⟨_,rfl⟩)

theorem first_odd_iff (q : ℕ) :
    FirstOdd G q ↔ IsLeast {z : ℤ | Odd z ∧ ∃ i : R.repSet, orbitDegree R i.val = z} (q : ℤ) := by
  constructor
  · intro h
    have lower {i : Fin n} (hi : R.opp i = i) (ho : Odd (R.fundDegree i)) :
        (q : ℤ) ≤ R.fundDegree i := by
      have hn := Int.toNat_of_nonneg (fund_nonneg red sc i)
      by_contra! lt
      have ho' : Odd (R.fundDegree i).toNat := by
        exact_mod_cast (show Odd ((R.fundDegree i).toNat : ℤ) from by rwa [hn])
      exact realizes_fixed red sc hi hn.symm (h.2.2.2 _ ho' (by omega)).1
    obtain ⟨i,hi,ho,hle⟩ := odd_node red sc h.1 h.2.1
    refine ⟨⟨by exact_mod_cast h.1,⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.ge⟩⟩,?_⟩⟩,?_⟩
    · exact (ite_eq_left hi).trans (le_antisymm hle (lower hi ho))
    rintro _ ⟨ho,⟨j,rfl⟩⟩
    obtain ⟨hj,he⟩ := odd_orbit red sc ho
    rw [he] at ho ⊢
    exact lower hj ho
  rintro ⟨⟨ho,⟨i,he⟩⟩,hl⟩
  obtain ⟨hi,hf⟩ := odd_orbit red sc (he.symm ▸ ho)
  apply first_of_min red sc (by exact_mod_cast ho) hi (hf.symm.trans he)
  intro j hj hj'
  exact hl ⟨hj',⟨⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.ge⟩⟩,ite_eq_left hj⟩⟩

end
end PhaseTwo.ManuscriptDegrees
