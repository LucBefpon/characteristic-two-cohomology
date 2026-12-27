import CharTwo.SymbolCount

/-!
# Homogeneous pieces in the adic associated graded algebra
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

abbrev Tangent (m : Ideal R) := Gr (adic m)

variable {m : Ideal R} {i j : ℕ} {x y : Tangent m}

def piece (K : Type) [Field K] [Algebra K R] (m : Ideal R) (i : ℕ) :
    Submodule K (Tangent m) := (projectionLinear K (adic m) i).range

theorem mem_piece : x ∈ piece K m i ↔ ∃ a ha, term (adic m) i a ha = x :=
  mem_homogeneous (adic m)

theorem project_piece (i : ℕ) (x : Tangent m) :
    proj (adic m) i x ∈ piece K m i := ⟨x,rfl⟩

theorem project_of_piece (hx : x ∈ piece K m i) (j : ℕ) :
    proj (adic m) j x = if j = i then x else 0 := by
  obtain ⟨a,ha,rfl⟩ := mem_piece.mp hx
  exact proj_term _ _ _ _ _

theorem project_eq (hx : x ∈ piece K m i) : proj (adic m) i x = x :=
  (project_of_piece hx i).trans (ite_eq_left rfl)

theorem mul_piece (hx : x ∈ piece K m i) (hy : y ∈ piece K m j) :
    x * y ∈ piece K m (i+j) := by
  obtain ⟨a,ha,rfl⟩ := mem_piece.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_piece.mp hy
  exact mem_piece.mpr ⟨a*b,Symbol.mul_mem ha hb,(term_mul _ _ _).symm⟩

theorem project_mul (hx : x ∈ piece K m i) (y : Tangent m) (j : ℕ) :
    proj (adic m) (i+j) (x*y) = x * proj (adic m) j y := by
  induction y using gr_induction (adic m) with
  | zero => simp
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
  | hom k a ha =>
    have h : term (adic m) k a ha ∈ piece K m k := mem_piece.mpr ⟨a,ha,rfl⟩
    rw [project_of_piece (mul_piece hx h),project_of_piece h]
    by_cases hj : j = k <;> simp [hj]

theorem project_mul_low (hx : x ∈ piece K m i) (y : Tangent m) (hj : j < i) :
    proj (adic m) j (x*y) = 0 := by
  induction y using gr_induction (adic m) with
  | zero => simp
  | add a b ha hb => rw [mul_add,map_add,ha,hb,add_zero]
  | hom k a ha =>
    have h : term (adic m) k a ha ∈ piece K m k := mem_piece.mpr ⟨a,ha,rfl⟩
    rw [project_of_piece (mul_piece hx h),ite_eq_right (by omega : j ≠ i+k)]

theorem project_square [CharP (Tangent m) 2] (x : Tangent m) (i : ℕ) :
    proj (adic m) (i+i) (x^2) = proj (adic m) i x ^ 2 := by
  induction x using gr_induction (adic m) with
  | zero => simp
  | add a b ha hb => rw [CharTwo.add_sq,map_add,ha,hb,map_add,CharTwo.add_sq]
  | hom k a ha =>
    rw [sq,term_mul,proj_term,proj_term]
    split_ifs with h₁ h₂
    · exact (term_mul _ _ _).symm.trans (sq _).symm
    · omega
    · omega
    · simp

theorem of_degree_one (I : Ideal (Tangent m)) (h : ∀ x ∈ piece K m 1, x ∈ I)
    (i : ℕ) (x : Tangent m) (hx : x ∈ piece K m (i+1)) : x ∈ I := by
  obtain ⟨a,ha,rfl⟩ := mem_piece.mp hx
  have hc : a ∈ m^i * m := by rw [← pow_succ]; exact ha
  suffices ∀ b ∈ m^i * m, ∃ hb : b ∈ adic m (i+1), term (adic m) (i+1) b hb ∈ I from
    (this a hc).choose_spec
  intro b hb
  refine Submodule.mul_induction_on hb ?_ ?_
  · intro y hy z hz
    have hz' : z ∈ adic m 1 := by simpa [adic]
    have hy' : y ∈ adic m i := hy
    refine ⟨Symbol.mul_mem hy' hz',?_⟩
    rw [← term_mul (adic m) hy' hz']
    exact I.mul_mem_left _ (h _ (mem_piece.mpr ⟨z,hz',rfl⟩))
  · intro y z hy hz
    obtain ⟨hy',hy⟩ := hy
    obtain ⟨hz',hz⟩ := hz
    refine ⟨(adic m (i+1)).add_mem hy' hz',?_⟩
    rw [← term_add _ hy' hz']
    exact I.add_mem hy hz

end
end PhaseTwo.Multiplicity
