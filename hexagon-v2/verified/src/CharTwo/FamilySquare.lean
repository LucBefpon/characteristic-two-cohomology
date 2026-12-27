import CharTwo.FamilyQuotient

/-!
# Compatibility of the Rees comparison with the given symbol map

The calculation is made on every cycle, with no homogeneity hypothesis.
After reduction at zero the relative homology comparison induces the
specific symbol isomorphism, including its choice of grading.
-/
namespace CharTwo.Family
noncomputable section
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 650000

variable (K : Type) {R : Type} [Field K] [CommRing R] [Algebra K R]
  (W : ℕ → Ideal R) [Filtration W]


theorem special_mon_pos {i : ℤ} (hi : 0 < i) (x : R) (hx : x ∈ W (-i).toNat) :
    special K W (mon K W i x hx) = 0 := by
  rw [special_zero,← (filtration K W).proj_zero_iff]
  apply ((filtration K W).term_zero_iff ⟨x,hx⟩).mpr
  change x ∈ W (-(i-1)).toNat
  rw [show (-(i-1)).toNat = 0 by omega]
  exact mem_zero W _

theorem special_mon_neg {i : ℤ} (hi : i ≤ 0) (x : R) (hx : x ∈ W (-i).toNat) :
    special K W (mon K W i x hx) = term W (-i).toNat x hx := by
  have he : mon K W i x hx = liftTerm K W (-i).toNat x hx :=
    mon_congr K W (i := i) (j := -((-i).toNat : ℤ)) (by omega) rfl
  rw [he,special_lift]

end
end CharTwo.Family

namespace CharTwo.Symbol.Tangent
noncomputable section
open Family
set_option autoImplicit false
set_option maxHeartbeats 750000

variable (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]
  {s : A →+* A} [Fixes K s] {m : Ideal A} (h : Tangent s m)

open Frontier.Tate
variable [CharP A 2]

def reduceCycle : (h.periodic K).cycles →+ (h.differential K).cycles where
  toFun z := ⟨special K (adic m) z.val,by
    change h.delta (special K (adic m) z.val) = 0
    rw [h.special_operator K,show h.operator K z.val = 0 from z.prop,map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

theorem reduceCycle_val (z : (h.periodic K).cycles) :
    (h.reduceCycle K z).val = special K (adic m) z.val := rfl

theorem read_toCycles (x : Rees K (fixedOrder s m)) :
    h.readCycles K (h.toCycles K x) = classes K s m x :=
  congrArg (classes K s m) ((h.fixedCycles K).symm_apply_apply x)

theorem toCycles_mon (i : ℤ) (x : fixedRing s) (hx : x ∈ fixedOrder s m (-i).toNat) :
    (h.toCycles K (mon K (fixedOrder s m) i x hx)).val = mon K (adic m) i x.val hx :=
  (preserve_fixed K s m).reesMap_incl i ⟨x,hx⟩

end
end CharTwo.Symbol.Tangent

namespace CharTwo.Symbol
open Frontier.Tate
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 800000

namespace Comparison
variable {K A : Type} [Field K] [CommRing A] [CharP A 2] [Algebra K A]
  {s : A →+* A} [Fixes K s] {m : Ideal A} {h : Tangent s m} (e : Comparison K h)
include e

open Family

theorem relative_square (z : (h.periodic K).cycles) :
    e.equiv (special K (F s m) (e.relative ((h.periodic K).cls z))) =
      (h.differential K).cls (h.reduceCycle K z) := by
  change e.equiv (special K (F s m) (h.readCycles K z)) = _
  obtain ⟨b,rfl⟩ := (h.toCycles_bijective K).2 z
  rw [h.read_toCycles K]
  induction b using Family.induction K (fixedOrder s m) with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | term i x hx =>
    have hm : x.val ∈ m ^ (-i).toNat := hx
    have hc : classes K s m (mon K (fixedOrder s m) i x hx) =
        mon K (F s m) i (cls s x) (cls_mem_F hm) :=
      (preserve_class K s m).reesMap_incl i ⟨x,hx⟩
    rw [hc]
    rcases lt_or_ge 0 i with hi|hi
    · have hz : h.reduceCycle K (h.toCycles K (mon K (fixedOrder s m) i x hx)) = 0 := by
        apply Subtype.ext
        rw [h.reduceCycle_val K,h.toCycles_mon K]
        exact special_mon_pos K (adic m) hi x.val hm
      rw [special_mon_pos _ _ hi,hz,map_zero,map_zero]
    · rw [special_mon_neg _ _ hi,e.formula _ x hm]
      apply congrArg (h.differential K).cls
      apply Subtype.ext
      rw [h.reduceCycle_val K,h.toCycles_mon K]
      exact (special_mon_neg K (adic m) hi x.val hm).symm

end Comparison
end
end CharTwo.Symbol
