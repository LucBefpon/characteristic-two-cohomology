import CharTwo.VertexTorusDiagonal

/-!
# Primitive normalization of a diagonal cocharacter

A nonzero integral cocharacter admits a primitive division with the
same pointwise image over the algebraically closed field. The Bézout
character gives the coordinate on that last factor.
-/

noncomputable section
namespace CharTwo.Lattice.Diagonal

set_option autoImplicit false
variable {K : Type} [Field K] {n : ℕ}

theorem unit_pair (v : Lattice n) (i : Fin n) : pair (unitVector i) v = v i := by
  rw [pair,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [unitVector]
  intro j _ h
  simp [unitVector,h]

theorem right_smul (a v : Lattice n) (m : ℤ) : pair a (m • v) = m * pair a v := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem primitive {v : Lattice n} (hv : v ≠ 0) :
    ∃ (m : ℤ) (w z : Lattice n), m ≠ 0 ∧ v = m • w ∧ pair z w = 1 := by
  let f : Lattice n →ₗ[ℤ] ℤ :=
    { toFun a := pair a v
      map_add' a b := add_pair _ _ _
      map_smul' m a := smul_pair _ _ _ }
  let m := Submodule.IsPrincipal.generator f.range
  have hv' (i : Fin n) : ∃ c : ℤ, m * c = v i := by
    have hi : v i ∈ f.range := ⟨unitVector i,unit_pair v i⟩
    rw [← Submodule.IsPrincipal.span_singleton_generator f.range] at hi
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hi
    exact ⟨c,(mul_comm m c).trans hc⟩
  choose w hw using hv'
  obtain ⟨z,hz⟩ := Submodule.IsPrincipal.generator_mem f.range
  have he : v = m • w := funext fun i => (hw i).symm
  have hm : m ≠ 0 := fun h => hv (by rw [he,h,zero_smul])
  refine ⟨m,w,z,hm,he,mul_left_cancel₀ hm ?_⟩
  change pair z v = m at hz
  rw [he,right_smul] at hz
  rw [hz,mul_one]

theorem unit_root [IsAlgClosed K] (x : Kˣ) {m : ℤ} (hm : m ≠ 0) :
    ∃ z : Kˣ, z ^ m = x := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) (Int.natAbs_pos.mpr hm)
  have hu' : u ≠ 0 := by
    intro he
    rw [he,zero_pow (Int.natAbs_pos.mpr hm).ne'] at hu
    exact (Units.ne_zero x) hu.symm
  let z := Units.mk0 u hu'
  have he : z ^ m.natAbs = x := Units.ext (by rw [Units.val_pow_eq_pow_val];exact hu)
  rw [← zpow_natCast,Int.natCast_natAbs] at he
  rcases le_total 0 m with hn|hn
  · rw [abs_of_nonneg hn] at he
    exact ⟨z,he⟩
  rw [abs_of_nonpos hn,zpow_neg] at he
  exact ⟨z⁻¹,by rw [inv_zpow,he]⟩

theorem cocharacter_smul (v : Lattice n) (m : ℤ) (z : Kˣ) :
    cocharacter (m • v) z = cocharacter v (z ^ m) := by
  funext i
  simp only [cocharacter,Pi.smul_apply,smul_eq_mul,zpow_mul]

theorem of_smul [IsAlgClosed K] {U : Subgroup (TorusPoints K n)}
    {v : Lattice n} {m : ℤ} (hm : m ≠ 0)
    (h : ∀ z, cocharacter (m • v) z ∈ U) (z : Kˣ) : cocharacter v z ∈ U := by
  obtain ⟨w,rfl⟩ := unit_root z hm
  rw [← cocharacter_smul]
  exact h w

end CharTwo.Lattice.Diagonal
