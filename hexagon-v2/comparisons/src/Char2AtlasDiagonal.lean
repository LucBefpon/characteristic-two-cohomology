import Char2AtlasIdeals

/-!
Closed diagonal on affine products implies the chart landing criterion.
A diagonal point is the kernel of the map to a *common residue field*.
Simply asking the two projected primes to define the same point of Y
would give the wrong subset of Spec(T ⊗ B).
-/
namespace Char2Atlas
open TopologicalSpace PrimeSpectrum Algebra.TensorProduct
open CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} {T B : Subalgebra K E}

namespace Affine
variable (c : Affine L T) (d : Affine L B)

theorem le_at {y : Y} (hy : y ∈ c.domain) : T ≤ L y := by
  obtain ⟨p, rfl⟩ := hy
  exact fun a ha => c.base_mem p ⟨a, ha⟩

theorem generic_in [PreirreducibleSpace Y] {V : Opens Y} (h : (V : Set Y).Nonempty) :
    c.pt ⊥ ∈ V := by
  obtain ⟨_, ⟨p, rfl⟩, hv⟩ := nonempty_preirreducible_inter c.domain.isOpen V.isOpen
    ⟨_, c.mem_domain ⊥⟩ h
  exact c.generic_mem p hv

variable [∀ y, IsLocalRing (L y)]

def diagonalPoint {y : Y} (ht : T ≤ L y) (hb : B ≤ L y) : PrimeSpectrum (T ⊗[K] B) :=
  ⟨(IsLocalRing.maximalIdeal (L y)).comap
    (productMap (Subalgebra.inclusion ht) (Subalgebra.inclusion hb)), inferInstance⟩

def diagonal : Set (PrimeSpectrum (T ⊗[K] B)) :=
  {q | ∃ (y : Y) (ht : y ∈ c.domain) (hb : y ∈ d.domain),
    q = diagonalPoint (c.le_at ht) (d.le_at hb)}

omit [TopologicalSpace Y] [∀ y, IsLocalRing (L y)] in
theorem product_val {y : Y} (ht : T ≤ L y) (hb : B ≤ L y) (a : T ⊗[K] B) :
    (productMap (Subalgebra.inclusion ht) (Subalgebra.inclusion hb) a : E) =
      productMap T.val B.val a :=
  product_apply _ _ (L y).val a

theorem diagonal_right [IsFractionRing B E] (p : PrimeSpectrum B)
    (ht : T ≤ L (d.pt p)) (hb : B ≤ L (d.pt p)) (b : B) :
    includeRight b ∈ (diagonalPoint ht hb).asIdeal ↔ b ∈ p.asIdeal := by
  change productMap (Subalgebra.inclusion ht) (Subalgebra.inclusion hb)
    (includeRight b) ∈ IsLocalRing.maximalIdeal (L (d.pt p)) ↔ _
  rw [product_right]
  exact ((d.marked p).base b).choose_spec

theorem zero_at_generic [IsFractionRing T E] (a : L (c.pt ⊥))
    (ha : a ∈ IsLocalRing.maximalIdeal (L (c.pt ⊥))) : (a : E) = 0 := by
  have h := c.marked ⊥
  obtain ⟨s, b, hs, he⟩ := h.present a.property
  have hb : b = 0 := Ideal.mem_bot.mp ((h.satisfies hs he).choose_spec.mp ha)
  change (a : E) * (s : E) = (b : E) at he
  rw [hb, Subalgebra.coe_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (ne_zero_of_avoids hs)

theorem generic_diagonal_le [IsFractionRing T E] (hg : c.pt ⊥ ∈ d.domain)
    {y : Y} (ht : T ≤ L y) (hb : B ≤ L y) :
    diagonalPoint (c.le_at (c.mem_domain ⊥)) (d.le_at hg) ≤ diagonalPoint ht hb := by
  intro a ha
  have he : productMap T.val B.val a = 0 := by
    rw [← product_val (c.le_at (c.mem_domain ⊥)) (d.le_at hg)]
    exact c.zero_at_generic _ ha
  have hv : productMap (Subalgebra.inclusion ht) (Subalgebra.inclusion hb) a = 0 :=
    Subtype.ext ((product_val ht hb a).trans he)
  exact (show productMap (Subalgebra.inclusion ht) (Subalgebra.inclusion hb) a ∈
    IsLocalRing.maximalIdeal (L y) from hv.symm ▸ (IsLocalRing.maximalIdeal (L y)).zero_mem)

/-- The value in the given target chart must be the actual point in Y. -/
theorem lands [PreirreducibleSpace Y] [IsFractionRing T E] [IsFractionRing B E]
    (sep : IsClosed (c.diagonal d)) {y : Y} (hy : y ∈ d.domain) (ht : T ≤ L y) :
    y ∈ c.domain := by
  have hg := c.generic_in (V := d.domain) ⟨_, d.mem_domain ⊥⟩
  have h₀ := c.generic_diagonal_le d hg ht (d.le_at hy)
  have h₁ : diagonalPoint ht (d.le_at hy) ∈ c.diagonal d :=
    (closure_minimal (Set.singleton_subset_iff.mpr
      (show diagonalPoint (c.le_at (c.mem_domain ⊥)) (d.le_at hg) ∈ c.diagonal d from
        ⟨_, c.mem_domain ⊥, hg, rfl⟩)) sep) ((le_iff_mem_closure _ _).mp h₀)
  obtain ⟨x, hx, hx', he⟩ := h₁
  obtain ⟨p, rfl⟩ := hy
  obtain ⟨q, rfl⟩ := hx'
  have hp : p = q := by
    apply PrimeSpectrum.ext
    ext b
    rw [← d.diagonal_right p ht (d.le_at (d.mem_domain p)) b,
        ← d.diagonal_right q (c.le_at hx) (d.le_at (d.mem_domain q)) b, he]
  exact hp.symm ▸ hx

end Affine

variable [∀ y, IsLocalRing (L y)]

def ClosedDiagonal {T : ι → Subalgebra K E} (c : ∀ i, Affine L (T i)) : Prop :=
  ∀ i j, IsClosed ((c i).diagonal (c j))

theorem ClosedDiagonal.chart_iff [PreirreducibleSpace Y] {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] {c : ∀ i, Affine L (T i)}
    (h : ClosedDiagonal c) (cover : ∀ y : Y, ∃ i, y ∈ (c i).domain) (i : ι) (y : Y) :
    y ∈ (c i).domain ↔ T i ≤ L y := by
  obtain ⟨j, hj⟩ := cover y
  exact ⟨(c i).le_at, (c i).lands (c j) (h i j) hj⟩

end
end Char2Atlas
