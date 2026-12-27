import PhaseTwo.ManuscriptLateClassical

/-! # Corollary 12.5 and Theorem 12.6, type A in Cartan matrix notation -/
namespace PhaseTwo.ManuscriptLate.Classical
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.PhaseTwo.AC CharTwo.DegreeTable
set_option autoImplicit false
set_option maxHeartbeats 980000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
variable {n : ℕ}

private theorem one_neighbor (f : Fin n → Prop) [DecidablePred f]
    (h : ∀ i j, f i → f j → i = j) : ∑ i, (if f i then (1:ℤ) else 0) ≤ 1 := by
  by_cases hf : ∃ i, f i
  · obtain ⟨i,hi⟩ := hf
    rw [Finset.sum_eq_single i,ite_eq_left hi]
    · intro j _ hj
      exact ite_eq_right fun hj' => hj (h _ _ hj' hi)
    · simp
  simp [not_exists.mp hf]

theorem of_A (red : G.Reductive) (ht : HasType d (typeA n)) : TypeAC d := by
  apply (rowBound_iff_typeAC (root_structure K G red F d).1.support).mp
  intro a
  obtain ⟨i,rfl⟩ := ht.simpleEquiv.surjective a
  rw [← Equiv.sum_comp ht.simpleEquiv (off d (ht.simpleEquiv i))]
  have he (j : Fin n) : off d (ht.simpleEquiv i) (ht.simpleEquiv j) =
      (if i.val + 1 = j.val then 1 else 0) + (if j.val + 1 = i.val then 1 else 0) := by
    simp only [off,ht.simpleEquiv.injective.eq_iff,cartan,ht.cartan]
    change (if i = j then 0 else -cartanA n i j) = _
    simp only [cartanA,Fin.ext_iff]
    split_ifs <;> omega
  simp only [he,Finset.sum_add_distrib]
  have hl := one_neighbor (fun j : Fin n => i.val + 1 = j.val) (by intros; omega)
  have hr := one_neighbor (fun j : Fin n => j.val + 1 = i.val) (by intros; omega)
  exact add_le_add hl hr

theorem nonreduced_A (red : G.Reductive) (hn : 2 ≤ n) (ht : HasType d (typeA n)) :
    ¬ IsReduced (G.Q ⧸ G.polyD.equations) ∧ ¬ IsReduced (A ⧸ Inversion.equations G.σ) := by
  obtain ⟨hl,hg⟩ := Metric.other_nonreduced red (.A hn ht)
  exact ⟨hl,hg (of_type red (of_A red ht)).1⟩

end
end PhaseTwo.ManuscriptLate.Classical
