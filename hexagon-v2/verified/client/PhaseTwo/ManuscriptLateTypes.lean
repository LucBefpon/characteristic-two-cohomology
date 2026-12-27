import PhaseTwo.ManuscriptLateMetric
import CharTwo.DegreeTableBridge
import CharTwo.DegreeTableA
import CharTwo.DegreeTableB
import CharTwo.DegreeTableD
import CharTwo.DegreeTableE6
import CharTwo.DegreeTableE7
import CharTwo.DegreeTableE8
import CharTwo.DegreeTableF4
import CharTwo.DegreeTableG2

/-! # Theorem 12.6, excluding the nonsymplectic simple types

The integral pairing condition descends to simple roots by reflection.
Each row of the listed Cartan matrices has an odd entry. The result
applies directly to the affine group with that based root system,
irrespective of the choice of its central lattice.
-/
namespace PhaseTwo.ManuscriptLate.Metric
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.DegreeTable
open CharTwo.Extension.WeylInvolutions PhaseTwo.Span
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {n : ℕ} {R : CartanSystem n}

theorem detected_simple (red : G.Reductive)
    (hs : ∀ i : Node d, ∃ j : Node d, ¬ Even (cartan d i j)) :
    Detected d := by
  obtain ⟨r,hd⟩ := root_structure K G red F d
  suffices h : ∀ (m : ℕ) (x : F.P), x ∈ d.roots → d.height x ≤ m → ¬ EvenWeight d x from
    fun x hx => h (d.height x).toNat x hx (by omega)
  intro m
  induction m with
  | zero =>
    intro x hx he
    have := r.support.positive _ hx
    omega
  | succ m ih =>
    intro x hx ht he
    by_cases h : x ∈ simpleRoots d.roots
    · obtain ⟨j,hj⟩ := hs ⟨x,h⟩
      exact hj (he j)
    obtain ⟨a,ha,hr,hlt⟩ := LeviCheck.Position.shorter r.support hd hx h
    apply ih _ hr (by omega)
    intro i
    rw [reflection_apply,sub_pair,smul_pair]
    exact (he i).sub ((he ⟨a,ha⟩).mul_right _)

/-- Row witnesses for the concrete Cartan matrices. -/
def OddRows (R : CartanSystem n) : Prop :=
  ∀ i : Fin n, ∃ j : Fin n, R.C i j = -1 ∨ R.C i j = -3

theorem of_rows (red : G.Reductive) (ht : HasType d R) (hn : 0 < n) (h : OddRows R) :
    ¬ IsReduced (G.Q ⧸ G.polyD.equations) ∧
      (IsIntegrallyClosed G.Cone → ¬ IsReduced (A ⧸ Inversion.equations G.σ)) := by
  apply nonreduced red ⟨_,ht.simple_mem_roots ⟨0,hn⟩⟩
  apply detected_simple red
  intro i
  obtain ⟨a,rfl⟩ := ht.simpleEquiv.surjective i
  obtain ⟨j,hj⟩ := h a
  refine ⟨ht.simpleEquiv j,?_⟩
  rw [cartan,ht.cartan,Int.even_iff]
  omega

theorem oddRowsA (hn : 2 ≤ n) : OddRows (typeA n) := by
  intro i
  suffices h : ∃ j, cartanA n i j = -1 by
    obtain ⟨j,hj⟩ := h
    exact ⟨j,.inl hj⟩
  by_cases hi : i.val = 0
  · refine ⟨⟨1,by omega⟩,?_⟩
    simp only [cartanA,Fin.ext_iff]
    split_ifs <;> omega
  refine ⟨⟨i.val-1,by omega⟩,?_⟩
  simp only [cartanA,Fin.ext_iff]
  split_ifs <;> omega

private theorem difference (f : Fin n → ℤ) (j : Fin n) (hj : j.val + 1 < n) :
    (∑ k : Fin n, f k * ((if k.val = j.val then (1 : ℤ) else 0) -
      (if k.val = j.val+1 then 1 else 0))) = f j - f ⟨j.val+1,hj⟩ := by
  have he (i : Fin n) : ∑ k : Fin n, f k * (if k.val = i.val then (1 : ℤ) else 0) = f i := by
    simp [Fin.val_inj]
  simp only [mul_sub,Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (he j) (he ⟨j.val+1,hj⟩)

theorem oddRowsB (hn : 3 ≤ n) : OddRows (typeB n) := by
  intro i
  suffices h : ∃ j : Fin n, ∃ hj : j.val + 1 < n,
      embedB n i j - embedB n i ⟨j.val+1,hj⟩ = -1 by
    obtain ⟨j,hj,he⟩ := h
    refine ⟨j,.inl ?_⟩
    change cartanB n i j = -1
    simp only [cartanB,corootEmbedB,hj,ite_true]
    exact (difference _ j hj).trans he
  by_cases hi : i.val = 0
  · refine ⟨⟨1,by omega⟩,by dsimp; omega,?_⟩
    unfold embedB
    dsimp
    split_ifs <;> omega
  refine ⟨⟨i.val-1,by omega⟩,by dsimp; omega,?_⟩
  unfold embedB
  dsimp
  split_ifs <;> omega

theorem oddRowsD (hn : 3 ≤ n) : OddRows (typeD n hn) := by
  intro i
  suffices h : ∃ j : Fin n, ∃ hj : j.val + 1 < n,
      embedD n i j - embedD n i ⟨j.val+1,hj⟩ = -1 by
    obtain ⟨j,hj,he⟩ := h
    refine ⟨j,.inl ?_⟩
    change cartanD n i j = -1
    unfold cartanD
    have hz (k : Fin n) : embedD n j k =
        (if k.val = j.val then 1 else 0) - (if k.val = j.val+1 then 1 else 0) := by
      rw [embedD,ite_eq_left hj]
    simp only [hz]
    exact (difference _ j hj).trans he
  by_cases hi : i.val = 0
  · refine ⟨⟨1,by omega⟩,by dsimp; omega,?_⟩
    unfold embedD
    dsimp
    split_ifs <;> omega
  by_cases hj : i.val+1 < n
  · refine ⟨⟨i.val-1,by omega⟩,by dsimp; omega,?_⟩
    unfold embedD
    dsimp
    split_ifs <;> omega
  refine ⟨⟨n-3,by omega⟩,by dsimp; omega,?_⟩
  unfold embedD
  dsimp
  split_ifs <;> omega

/-- The nonsymplectic simple types of the printed statement, given by
their actual Cartan matrices. This convention puts A₁ and B₂ with C. -/
inductive Other (d : F.Data) : Prop where
  | A {n : ℕ} : 2 ≤ n → HasType d (typeA n) → Other d
  | B {n : ℕ} : 3 ≤ n → HasType d (typeB n) → Other d
  | D {n : ℕ} (hn : 3 ≤ n) : HasType d (typeD n hn) → Other d
  | E6 : HasType d typeE6 → Other d
  | E7 : HasType d typeE7 → Other d
  | E8 : HasType d typeE8 → Other d
  | F4 : HasType d typeF4 → Other d
  | G2 : HasType d typeG2 → Other d

theorem other_nonreduced (red : G.Reductive) (ht : Other d) :
    ¬ IsReduced (G.Q ⧸ G.polyD.equations) ∧
      (IsIntegrallyClosed G.Cone → ¬ IsReduced (A ⧸ Inversion.equations G.σ)) := by
  cases ht with
  | A hn h => exact of_rows red h (by omega) (oddRowsA hn)
  | B hn h => exact of_rows red h (by omega) (oddRowsB hn)
  | D hn h => exact of_rows red h (by omega) (oddRowsD hn)
  | E6 h => exact of_rows red h (by decide) (by unfold OddRows; decide)
  | E7 h => exact of_rows red h (by decide) (by unfold OddRows; decide)
  | E8 h => exact of_rows red h (by decide) (by unfold OddRows; decide)
  | F4 h => exact of_rows red h (by decide) (by unfold OddRows; decide)
  | G2 h => exact of_rows red h (by decide) (by unfold OddRows; decide)

end
end PhaseTwo.ManuscriptLate.Metric
