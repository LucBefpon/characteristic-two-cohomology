import CharTwo.SymbolBiOrderPositiveStage
import CharTwo.SymbolBiOrderCartanShift

/-! # Leading Laurent coefficients in the tilted height filtration -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)

namespace HeightIso
variable {d} (e : d.HeightIso (G.tateUntwist h.smooth))

/-- For odd m-j the column makes no contribution to the m-th grade. -/
def columnSymbol (m j : ℤ) : d.positiveColumn h m j →ₗ[K] d.Cartan :=
  if m = j + 2*((m-j)/2) then
    e.equiv.toLinearMap.comp (((d.tateChain h).term ((m-j)/2)).comp
      (Submodule.inclusion inf_le_right))
  else 0

theorem columnSymbol_apply {m j : ℤ} (x : d.positiveColumn h m j) :
    e.columnSymbol h m j x =
      if m = j + 2*((m-j)/2) then
        e.equiv (d.leading (G.tateUntwist h.smooth) ((m-j)/2) x.val x.property.2)
      else 0 := by
  unfold columnSymbol
  split <;> rfl

theorem columnSymbol_top {m j r : ℤ} (x : d.positiveColumn h m j)
    (hr : m = j + 2*r) (hx : x.val ∈ d.tateLevel h r) :
    e.columnSymbol h m j x = e.equiv (d.leading (G.tateUntwist h.smooth) r x.val hx) := by
  rw [e.columnSymbol_apply,ite_eq_left (by omega)]
  apply congrArg e.equiv
  have he : (m-j)/2 = r := by omega
  subst r
  rfl

theorem columnSymbol_zero {m j : ℤ} (x : d.positiveColumn h m j) :
    e.columnSymbol h m j x = 0 ↔ x.val ∈ d.tateLevel h ((m-1-j)/2) := by
  rw [e.columnSymbol_apply]
  split
  · rw [map_eq_zero_iff _ e.equiv.injective,d.leading_zero_iff,
      show (m-1-j)/2 = (m-j)/2 - 1 by omega]
  rw [show (m-1-j)/2 = (m-j)/2 by omega]
  exact iff_of_true rfl x.property.2

theorem columnSymbol_support {m j : ℤ} (x : d.positiveColumn h m j) (i : d.Λ)
    (hi : (e.columnSymbol h m j x).val.coeff i ≠ 0) :
    m = j + 2*d.height i.val ∧ 0 ≤ j + d.degree i.val := by
  rw [e.columnSymbol_apply] at hi
  split at hi
  · next hm =>
    have hn : e.readAt ((m-j)/2) i ⟨x.val,x.property.2⟩ ≠ 0 := by
      intro hz
      apply hi
      rw [← e.direct_coeff]
      exact congrArg Subtype.val hz
    have hb := e.order_bound h ⟨x.val,x.property.2⟩ x.property.1 hn
    rw [e.readAt_height hn]
    exact ⟨hm,by omega⟩
  exact (hi rfl).elim

theorem columnSymbol_shiftable {m j : ℤ} (x : d.positiveColumn h m j) :
    d.shiftable j (e.columnSymbol h m j x) :=
  fun i hi => (e.columnSymbol_support h x i hi).2

theorem columnSymbol_one : e.columnSymbol h 0 0 (d.columnOne h) = 1 := by
  rw [e.columnSymbol_top h (d.columnOne h) (r := 0) (by omega) (d.W_one (G.tateUntwist h.smooth))]
  exact (congrArg e.equiv (d.tateChain h).term_one).trans (map_one _)

theorem columnSymbol_mul {m n j k : ℤ}
    (x : d.positiveColumn h m j) (y : d.positiveColumn h n k) :
    e.columnSymbol h (m+n) (j+k) (d.columnMul h x y) =
      e.columnSymbol h m j x * e.columnSymbol h n k y := by
  by_cases hx : m = j + 2*((m-j)/2)
  · by_cases hy : n = k + 2*((n-k)/2)
    · rw [e.columnSymbol_top h x hx x.property.2,e.columnSymbol_top h y hy y.property.2,
        ← map_mul,d.leading_mul]
      exact e.columnSymbol_top h _ (by omega) _
    rw [e.columnSymbol_apply h y,ite_eq_right hy,mul_zero]
    exact (e.columnSymbol_zero h _).mpr (d.W_mono _
      (by omega : (m-j)/2 + (n-k)/2 ≤ (m+n-1-(j+k))/2)
      (d.W_mul _ x.property.2 y.property.2))
  rw [e.columnSymbol_apply h x,ite_eq_right hx,zero_mul]
  exact (e.columnSymbol_zero h _).mpr (d.W_mono _
    (by omega : (m-j)/2 + (n-k)/2 ≤ (m+n-1-(j+k))/2)
    (d.W_mul _ x.property.2 y.property.2))

end HeightIso
end CharTwo.AffineGroup.Flag.Data
