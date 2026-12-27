import Char2AtlasTransition
import Char2AtlasSectionStrong

/-! All global sections in every tensor power, in ordinary transition
coordinates. The identifications respect multiplication in different degrees. -/
namespace Char2Atlas.LineBundleCover
open TopologicalSpace CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} {B : Subalgebra K E} {M : CartierData L}
    {D : LineBundleCover L ι} {a : ι → E} {n m : ℕ}

namespace Presentation
variable (h : D.Presentation M a)

def coord (n : ℕ) : M.piece n →ₗ[K] D.matching n where
  toFun z := ⟨fun i => ⟨fun _ => a i ^ n * z.val, locally_const _,
    fun x => ((h.frame i).iff_mem x z.val).mp (z.property x.val)⟩, by
      intro i j y hi hj
      change a i ^ n * z.val = (D.g i j).val ⟨y, hi, hj⟩ ^ n * (a j ^ n * z.val)
      rw [← h.ratios i j y hi hj, div_pow, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero n (h.frame j).nz)]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => sec_ext fun _ => mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => sec_ext fun _ => mul_smul_comm _ _ _)

theorem coord_inj (n : ℕ) (y : Y) : Function.Injective (h.coord n) := by
  intro z w he
  obtain ⟨i, hi⟩ := D.cover y
  have eq : a i ^ n * z.val = a i ^ n * w.val :=
    congrArg (fun s : D.matching n => (s.val i).val ⟨y, hi⟩) he
  exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero n (h.frame i).nz) eq)

theorem coord_surj [PreirreducibleSpace Y] (n : ℕ) (y : Y) :
    Function.Surjective (h.coord n) := by
  intro s
  let t := fun i => ((h.frame i).trivialize n).symm (s.val i)
  have e (i j : ι) : M.res n (inf_le_left : D.U i ⊓ D.U j ≤ D.U i) (t i) =
      M.res n inf_le_right (t j) := by
    apply Subtype.ext
    funext x
    obtain ⟨x, hi, hj⟩ := x
    change (s.val i).val ⟨x, hi⟩ / a i ^ n = (s.val j).val ⟨x, hj⟩ / a j ^ n
    rw [div_eq_div_iff (pow_ne_zero _ (h.frame i).nz) (pow_ne_zero _ (h.frame j).nz),
      s.property i j x hi hj, ← h.ratios i j x hi hj, div_pow, mul_right_comm,
      div_mul_cancel₀ _ (pow_ne_zero _ (h.frame j).nz), mul_comm]
  obtain ⟨v, hv, _⟩ := M.sheaf n D.U (fun _ => le_top) (fun x => D.cover x.val) t e
  obtain ⟨z, rfl⟩ := (M.globalEquiv n y).surjective v
  refine ⟨z, Subtype.ext (funext fun i => sec_ext fun x => ?_)⟩
  have he : z.val = (s.val i).val x / a i ^ n :=
    congrArg (fun u : M.Sections n (D.U i) => u.val x) (hv i)
  change a i ^ n * z.val = _
  rw [he, mul_div_cancel₀ _ (pow_ne_zero n (h.frame i).nz)]

def equivalence [PreirreducibleSpace Y] (n : ℕ) (y : Y) :
    M.piece n ≃ₗ[K] D.matching n :=
  LinearEquiv.ofBijective (h.coord n) ⟨h.coord_inj n y, h.coord_surj n y⟩

theorem coord_mul (z : M.piece n) (w : M.piece m) (i : ι) :
    (h.coord (n + m) ⟨z.val * w.val, CartierData.piece_mul z.property w.property⟩).val i =
      (h.coord n z).val i * (h.coord m w).val i := by
  apply sec_ext
  intro x
  change a i ^ (n + m) * (z.val * w.val) = a i ^ n * z.val * (a i ^ m * w.val)
  rw [pow_add, mul_mul_mul_comm]

end Presentation

/-- Every transition atlas has a strong section ring, with all graded
pieces identified with its matching sections and products respected. -/
theorem strong [PreirreducibleSpace Y] (c : Affine L B) (hs : StrongSections L)
    (D : LineBundleCover L ι) :
    ∃ M : CartierData L, Strong M.sectionRing ∧
      ∃ v : ∀ n, M.piece n ≃ₗ[K] D.matching n, ∀ n m (z : M.piece n) (w : M.piece m) i,
        (v (n + m) ⟨z.val * w.val, CartierData.piece_mul z.property w.property⟩).val i =
          (v n z).val i * (v m w).val i := by
  obtain ⟨M, a, h⟩ := D.present c
  exact ⟨M, hs M, fun n => h.equivalence n (c.pt ⊥), fun _ _ => h.coord_mul⟩

end
end Char2Atlas.LineBundleCover
