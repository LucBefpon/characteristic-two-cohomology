import Char2AtlasSectionRing

/-!
The effective Cartier sheaf criterion implies the release Strong predicate
for every Cartier section ring. Use the existing Thin operator on the
ambient polynomial ring and prove the coefficient bounds for its restriction.
-/
namespace Char2Atlas
open CharTwo.Vertex.FRegular Polynomial
noncomputable section
set_option autoImplicit false

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} {I : ∀ y, Ideal (L y)}
    {M : CartierData L} {n e : ℕ} {z : E} {D : E →+ E}

omit [TopologicalSpace Y] in
theorem raise_exponent (he : 0 < e) (hd : FLinear e D) (h1 : D 1 = 1)
    (hr : ∀ y, ∀ w ∈ poles I y, D w ∈ L y) (n : ℕ) :
    ∃ (d : ℕ) (F : E →+ E), n ≤ d ∧ FLinear d F ∧ F 1 = 1 ∧
      ∀ y, ∀ w ∈ poles I y, F w ∈ L y := by
  induction n with
  | zero => exact ⟨e, D, Nat.zero_le _, hd, h1, hr⟩
  | succ n ih =>
    obtain ⟨d, F, hm, hf, hf1, hreg⟩ := ih
    refine ⟨e + d, D.comp F, by omega, hd.comp hf, (congrArg D hf1).trans h1, ?_⟩
    intro y w hw
    exact hr y _ (fun a _ => (L y).mul_mem a.property (hreg y w hw))

namespace CartierData

theorem thin_mem (hz : z ∈ M.piece n) (hn : z ≠ 0)
    (hd : FLinear e D) (hr : ∀ y, ∀ w ∈ poles (zeroIdeal hz) y, D w ∈ L y)
    {p : Polynomial E} (hp : p ∈ M.sectionRing) :
    Thin.op e n (D.comp (AddMonoidHom.mulRight z⁻¹)) p ∈ M.sectionRing := by
  intro j y
  rw [Thin.coeff_op]
  let b := p.coeff (n + 2 ^ e * j)
  let a := M.eqn y
  change a ^ j * D (b * z⁻¹) ∈ L y
  rw [← hd]
  apply hr y
  rw [zeroIdeal_poles]
  have eq : a ^ n * z * ((a ^ j) ^ (2 ^ e) * (b * z⁻¹)) = a ^ (n + 2 ^ e * j) * b := by
    calc
      _ = (a ^ n * (a ^ j) ^ (2 ^ e) * b) * (z * z⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ hn, mul_one, pow_add, mul_comm (2 ^ e), pow_mul]
  exact eq.symm ▸ (show a ^ (n + 2 ^ e * j) * b ∈ L y from hp _ y)

theorem strong [CharP E 2] [PreirreducibleSpace Y] {B : ι → Subalgebra K E}
    [∀ i, IsFractionRing (B i) E] {c : ∀ i, Affine L (B i)}
    (cover : ∀ y, ∃ i, y ∈ (c i).domain) (y₀ : Y)
    (h : CartierRetractions L) (M : CartierData L) : Strong M.sectionRing := by
  intro p hp
  have hn : p.val.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (fun he => hp (Subtype.ext he))
  have hz : p.val.leadingCoeff ∈ M.piece p.val.natDegree := p.property _
  obtain ⟨e, D, he, hd, h1, hr⟩ := retraction_field cover y₀ h (zeroIdeal_effective hz hn)
  obtain ⟨d, F, hm, hf, hf1, hreg⟩ := raise_exponent he hd h1 hr p.val.natDegree
  have ht : p.val.natDegree < 2 ^ d := hm.trans_lt Nat.lt_two_pow_self
  let f := F.comp (AddMonoidHom.mulRight p.val.leadingCoeff⁻¹)
  let op := Thin.op d p.val.natDegree f
  have hlin : FLinear d op := Thin.linear (hf.scale _) ht
  let g : M.sectionRing →+ M.sectionRing := {
    toFun q := ⟨op q.val, thin_mem hz hn hf hreg q.property⟩
    map_zero' := Subtype.ext (map_zero op)
    map_add' a b := Subtype.ext (map_add op a.val b.val) }
  refine ⟨d, g, fun a b => Subtype.ext ?_, Subtype.ext ?_⟩
  · change op ((a ^ (2 ^ d) : M.sectionRing).val * b.val) = a.val * op b.val
    rw [Subalgebra.coe_pow, hlin]
  · have eq : f p.val.leadingCoeff = 1 := by
      change F (p.val.leadingCoeff * p.val.leadingCoeff⁻¹) = 1
      rw [mul_inv_cancel₀ hn, hf1]
    exact (Thin.isolates (f := f) p.val ht).trans ((congrArg C eq).trans (map_one _))

end CartierData

def StrongSections (L : Y → Subalgebra K E) : Prop :=
  ∀ M : CartierData L, Strong M.sectionRing

theorem strong_sections [CharP K 2] [PreirreducibleSpace Y] {B : ι → Subalgebra K E}
    [∀ i, IsFractionRing (B i) E] {c : ∀ i, Affine L (B i)}
    (cover : ∀ y, ∃ i, y ∈ (c i).domain) (y₀ : Y)
    (h : CartierRetractions L) : StrongSections L := by
  let := charP_of_injective_algebraMap (algebraMap K E).injective 2
  exact CartierData.strong cover y₀ h

end
end Char2Atlas
