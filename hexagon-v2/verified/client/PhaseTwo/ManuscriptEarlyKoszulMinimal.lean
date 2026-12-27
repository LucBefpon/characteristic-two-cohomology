import PhaseTwo.ManuscriptEarlyKoszulBasis

/-! # Independence in the lowest allowed degree -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

variable {M : Parts R B}

omit [IsScalarTower K A B] in
theorem bases_pure (h : ∀ b, ∀ x ∈ M b, x ≠ 0 → (r:ℤ) ≤ size b) :
    (bases M r).Pure r := fun i =>
  le_antisymm (bases_bound M r i) (h _ _ (gen_mem M r i) (gen_ne M r i))

theorem present_minimal (hp : (bases M r).Pure r) (ha : size a = r)
    {x : (bases M r).idx → A} (hx : x ∈ free R (bases M r) a) (he : present M r x = 0) :
    x = 0 := by
  have hu (i : (bases M r).idx) (hi : x i ≠ 0) : (bases M r).deg i = a :=
    eq_of_size (sub_nonneg.mp (R.pos (rows_iff.mp hx i) hi)) (by rw [ha,hp i])
  funext i
  by_contra hn
  have hi := hu i hn
  subst a
  obtain ⟨j,k⟩ := i
  let V (l : labels I r) := Fin (Module.finrank K (M l.val))
  change ∑ i : Σ l, V l, x i • gen M r i = 0 at he
  rw [Fintype.sum_sigma,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at he
  · have hx₀ (i : V j) : ∃ c : K, c • (1:A) = x ⟨j,i⟩ := by
      have hm : x ⟨j,i⟩ ∈ R (j.val-j.val) := rows_iff.mp hx ⟨j,i⟩
      rw [sub_self,R.zero,Submodule.mem_span_singleton] at hm
      exact hm
    choose c hc using hx₀
    have hz : ∑ i, c i • family M j.val i = 0 := by
      apply (M j.val).subtype_injective
      rw [map_sum,map_zero,← he]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul,← hc,smul_assoc,one_smul]
      rfl
    have hk := congrArg ((family M j.val).coord k) hz
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)] at hk
    · rw [map_smul,Module.Basis.coord_apply,Module.Basis.repr_self,
        Finsupp.single_eq_same,smul_eq_mul,mul_one] at hk
      exact hn (by change x ⟨j,k⟩ = 0;rw [← hc,hk,zero_smul])
    · intro i _ hik
      rw [map_smul,Module.Basis.coord_apply,Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Ne.symm hik),smul_zero]
  · intro l _ hl
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz : x ⟨l,i⟩ = 0 := Classical.byContradiction fun h =>
      hl (Subtype.ext (hu ⟨l,i⟩ h))
    rw [hz,zero_smul]

end
end PhaseTwo.Manuscript.Koszul
