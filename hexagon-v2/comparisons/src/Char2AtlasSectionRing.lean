import Char2AtlasCartierData
import CharTwo.StrongPolynomial

/-!
The section ring inside E[X]. Its degree n coefficient space is the module
of global sections above. A nonzero coefficient gives an effective Cartier
divisor, even if the original divisor is not effective.
-/
namespace Char2Atlas.CartierData
open TopologicalSpace Polynomial
noncomputable section
set_option autoImplicit false

variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} {M : CartierData L} {n d : ℕ} {z w : E}

theorem piece_mul (hz : z ∈ M.piece n) (hw : w ∈ M.piece d) : z * w ∈ M.piece (n + d) := by
  intro y
  rw [pow_add, mul_mul_mul_comm]
  exact (L y).mul_mem (hz y) (hw y)

def sectionRing (M : CartierData L) : Subalgebra K (Polynomial E) where
  carrier := {p | ∀ n, p.coeff n ∈ M.piece n}
  algebraMap_mem' k n := by
    change (C (algebraMap K E k)).coeff n ∈ M.piece n
    rw [coeff_C]
    split_ifs with hn
    · subst n
      intro y
      rw [pow_zero, one_mul]; exact (L y).algebraMap_mem k
    · exact (M.piece n).zero_mem
  add_mem' {p q} hp hq n := by rw [coeff_add]; exact (M.piece n).add_mem (hp n) (hq n)
  mul_mem' {p q} hp hq n := by
    rw [coeff_mul]
    apply (M.piece n).sum_mem
    intro a ha
    rw [← Finset.mem_antidiagonal.mp ha]
    exact piece_mul (hp a.1) (hq a.2)

theorem mem_sectionRing {p : Polynomial E} :
    p ∈ M.sectionRing ↔ ∀ n, p.coeff n ∈ M.piece n := Iff.rfl

theorem monomial_mem : monomial n z ∈ M.sectionRing ↔ z ∈ M.piece n := by
  rw [mem_sectionRing]
  constructor
  · intro h
    simpa [coeff_monomial] using h n
  · intro h j
    by_cases he : n = j
    · subst j
      simpa [coeff_monomial] using h
    · simp [coeff_monomial, Ne.symm he]

def equation (hz : z ∈ M.piece n) (y : Y) : L y := ⟨M.eqn y ^ n * z, hz y⟩

def zeroIdeal (hz : z ∈ M.piece n) (y : Y) : Ideal (L y) := Ideal.span {equation hz y}

theorem zeroIdeal_poles (hz : z ∈ M.piece n) (y : Y) (w : E) :
    w ∈ poles (zeroIdeal hz) y ↔ M.eqn y ^ n * z * w ∈ L y := by
  constructor
  · exact fun h => h (equation hz y) (Ideal.mem_span_singleton_self _)
  intro h a ha
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [Subalgebra.coe_mul, mul_assoc]
  exact (L y).mul_mem t.property h

theorem zeroIdeal_effective (hz : z ∈ M.piece n) (hn : z ≠ 0) :
    EffectiveCartier (zeroIdeal hz) := by
  intro y
  obtain ⟨U, hy, a, h⟩ := M.frame_at y
  let s : Sec L U := ⟨fun _ => a ^ n * z, locally_const _,
    fun x => (h.iff_mem x z).mp (hz x.val)⟩
  refine ⟨U, hy, s, fun x => ⟨mul_ne_zero (pow_ne_zero _ h.nz) hn, ?_⟩⟩
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ rfl
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨⟨_, (L x.val).pow_mem (h.unit x).1 n⟩, Subtype.ext ?_⟩
    change (M.eqn x.val / a) ^ n * (a ^ n * z) = M.eqn x.val ^ n * z
    rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n h.nz)]
  · apply Ideal.span_le.mpr
    rintro _ rfl
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨⟨_, (L x.val).pow_mem (h.unit x).2 n⟩, Subtype.ext ?_⟩
    change (a / M.eqn x.val) ^ n * (M.eqn x.val ^ n * z) = a ^ n * z
    rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n (M.nz _))]

end
end Char2Atlas.CartierData
