import ProjBridgeMatch

/-! Locally constant generic values on every open, not just global sections.
These give an explicit all-open normalization by a nonzero section. -/
noncomputable section
namespace ProjBridge.Presentation
open TopologicalSpace Char2Atlas
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {D : LineBundleCover P.stalks ι} {M : CartierData P.stalks}
    {r : ι → E} (h : D.Presentation M r) {n : ℕ} {U V : Opens Y}

def value (s : Power D n U) (x : U) : E :=
  let i := (D.cover x.val).choose
  (s.val i).val ⟨x.val,x.property,(D.cover x.val).choose_spec⟩ / r i ^ n

include h in
theorem value_at (s : Power D n U) (x : U) (i : ι) (hi : x.val ∈ D.U i) :
    value (r := r) s x = (s.val i).val ⟨x.val,x.property,hi⟩ / r i ^ n := by
  let j := (D.cover x.val).choose
  have hj : x.val ∈ D.U j := (D.cover x.val).choose_spec
  change (s.val j).val ⟨_,x.property,hj⟩ / r j ^ n = _
  rw [s.property j i x.val x.property hj hi, ← h.ratios j i x.val hj hi,
    div_eq_div_iff (pow_ne_zero n (h.frame j).nz) (pow_ne_zero n (h.frame i).nz),
    div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero n (h.frame i).nz), mul_comm]

include h in
theorem value_coord (s : Power D n U) (x : U) (i : ι) (hi : x.val ∈ D.U i) :
    r i ^ n * value (r := r) s x = (s.val i).val ⟨x.val,x.property,hi⟩ := by
  rw [value_at h s x i hi, mul_div_cancel₀ _ (pow_ne_zero n (h.frame i).nz)]

include h in
theorem value_locally (s : Power D n U) : Locally (value (r := r) s) := by
  intro x
  obtain ⟨i, hi⟩ := D.cover x.val
  obtain ⟨W, hw, hw', he⟩ := sec_locally (s.val i) ⟨x.val,x.property,hi⟩
  refine ⟨W, hw, hw'.trans inf_le_left, fun y hy => ?_⟩
  rw [value_at h s y i (hw' hy).2, value_at h s x i hi, he ⟨_,y.property,(hw' hy).2⟩ hy]

include h in
theorem value_mem (s : Power D n U) (x : U) :
    M.eqn x.val ^ n * value (r := r) s x ∈ P.stalks x.val := by
  obtain ⟨i, hi⟩ := D.cover x.val
  apply ((h.frame i).iff_mem ⟨x.val,hi⟩ _).mpr
  rw [value_coord h s x i hi]
  exact sec_mem (s.val i) ⟨x.val,x.property,hi⟩

include h in
theorem value_global [PreirreducibleSpace Y] (y : Y) (s : Global D n) (x : (⊤ : Opens Y)) :
    value (r := r) s x = (coeff h y n s).val := by
  obtain ⟨i, hi⟩ := D.cover x.val
  apply mul_left_cancel₀ (pow_ne_zero n (h.frame i).nz)
  rw [value_coord h s x i hi, local_value h y s i x.val hi]

end ProjBridge.Presentation
end
