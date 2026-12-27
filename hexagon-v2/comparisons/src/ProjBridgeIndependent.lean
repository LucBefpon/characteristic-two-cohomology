import ProjBridgeReframe
import ProjBridgeComparison
import ProjBridgeLocus

/-! Changing a cover or a choice of bases preserves the section algebra
as a graded K-algebra, and preserves each nonvanishing open. -/
noncomputable section
namespace ProjBridge
open TopologicalSpace Char2Atlas ModSheaf
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K E Y ι κ τ : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [PreirreducibleSpace Y] {P : GivenSheaf K E Y}
    {T : τ → Subalgebra K E} [∀ i, IsFractionRing (T i) E] (a : P.Cover T)
    {D : LineBundleCover P.stalks ι} {D' : LineBundleCover P.stalks κ}
    {M : CartierData P.stalks} {r : ι → E} {t : κ → E}
    (h : D.Presentation M r) (h' : D'.Presentation M t) (y : Y)

namespace Presentation

include a in
theorem generator_iff {n : ℕ} (s : Global D n) (x : Y) :
    x ∈ nonvanishing s ↔
      ∃ w ∈ P.stalks x, w * (M.eqn x ^ n * (coeff h y n s).val) = 1 := by
  obtain ⟨i,hi⟩ := D.cover x
  rw [mem_nonvanishing_iff a s x i hi, ← local_value h y s i x hi]
  constructor
  · rintro ⟨w,hw,he⟩
    refine ⟨w * (r i / M.eqn x) ^ n,
      (P.stalks x).mul_mem hw ((P.stalks x).pow_mem ((h.frame i).unit ⟨x,hi⟩).2 n),?_⟩
    rw [div_pow, mul_assoc, ← mul_assoc (r i ^ n / M.eqn x ^ n),
      div_mul_cancel₀ _ (pow_ne_zero n (M.nz x)), he]
  · rintro ⟨w,hw,he⟩
    refine ⟨w * (M.eqn x / r i) ^ n,
      (P.stalks x).mul_mem hw ((P.stalks x).pow_mem ((h.frame i).unit ⟨x,hi⟩).1 n),?_⟩
    rw [div_pow, mul_assoc, ← mul_assoc (M.eqn x ^ n / r i ^ n),
      div_mul_cancel₀ _ (pow_ne_zero n (h.frame i).nz), he]

def changeDegree (n : ℕ) : Global D n ≃ₗ[K] Global D' n :=
  (coeff h y n).trans (coeff h' y n).symm

def changeAlgebra : SectionAlgebra D ≃ₐ[K] SectionAlgebra D' :=
  (equivalence h y).trans (equivalence h' y).symm

theorem change_graded (s : SectionAlgebra D) (n : ℕ) :
    changeAlgebra h h' y s n = changeDegree h h' y n (s n) := by
  apply (coeff h' y n).injective
  apply Subtype.ext
  rw [← equivalence_coeff]
  change (equivalence h' y ((equivalence h' y).symm (equivalence h y s))).val.coeff n =
    (coeff h' y n ((coeff h' y n).symm (coeff h y n (s n)))).val
  rw [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, equivalence_coeff]

include a in
theorem change_locus {n : ℕ} (s : Global D n) :
    nonvanishing (changeDegree h h' y n s) = nonvanishing s := by
  ext x
  change x ∈ nonvanishing (changeDegree h h' y n s) ↔ x ∈ nonvanishing s
  rw [generator_iff a h' y, generator_iff a h y, changeDegree, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

include a h h' y in
theorem change_ample (ha : Ample D) : Ample D' := by
  refine ⟨ha.1, fun x => ?_⟩
  obtain ⟨n,hn,s,hx,ho⟩ := ha.2 x
  exact ⟨n,hn,changeDegree h h' y n s,by rw [change_locus a]; exact hx,
    by rw [change_locus a]; exact ho⟩

end Presentation

namespace Frames
variable {L : ModSheaf P} (F : Frames L ι) (G : Frames L κ)
open Presentation

include a in
theorem independent (i : τ) :
    (Ample F.transition ↔ Ample G.transition) ∧
    ∃ (e : SectionAlgebra F.transition ≃ₐ[K] SectionAlgebra G.transition)
      (j : ∀ n, Global F.transition n ≃ₗ[K] Global G.transition n),
      (∀ s n, e s n = j n (s n)) ∧ (∀ n s, nonvanishing (j n s) = nonvanishing s) := by
  obtain ⟨M,r,t,h,h'⟩ := F.common a G i
  let y := (a.charts i).pt ⊥
  exact ⟨⟨change_ample a h h' y,change_ample a h' h y⟩,
    changeAlgebra h h' y,changeDegree h h' y,change_graded h h' y,fun _ => change_locus a h h' y⟩

end Frames
end ProjBridge
end
