import CharTwo.SymbolHopf
import CharTwo.SymbolSquareRows

/-!
# Highest lines from the big cell and from a dense Borel orbit

A normalized regular induced section generates the upper-unipotent
fixed line by restriction to the opposite big cell. For regular
squares on an orbit, the nonzero highest vectors have doubled weights.
The character on the stabilizing torus may be tested after untwisting.
-/
namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A Λ : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} (W : Weights K (G.Point K) Λ)

/-- Density of the product of the two opposite Borel subgroups. -/
def OppositeCell : Prop :=
  ∀ f ∈ G.regular.toLinearMap.range,
    (∀ u ∈ W.upper, ∀ t ∈ W.torus, ∀ v ∈ W.lower, f (u⁻¹*t⁻¹*v⁻¹) = 0) → f = 0

/-- Density of the Borel orbit when evaluated on the given regular functions. -/
def BorelDense (Y : Submodule K A) : Prop :=
  ∀ a ∈ Y, (∀ u ∈ W.upper, ∀ t ∈ W.torus, G.regular a (u⁻¹*t⁻¹) = 0) → a = 0

/-- The torus points fixing the orbit base point as tested on functions. -/
def baseTorus (Y : Submodule K A) : Set (G.Point K) :=
  {t | t ∈ W.torus ∧ ∀ a ∈ Y, G.regular a t⁻¹ = G.ε a}

variable {W} {Y : Submodule K A} {i : Λ}

theorem OppositeCell.zero (cell : OppositeCell W) (f : G.Induced W i)
    (hu : ∀ u ∈ W.upper, inducedAct W i u f = f) (hz : f.val 1 = 0) : f = 0 := by
  apply Subtype.ext
  apply cell _ f.property.1
  intro u h t ht v hv
  rw [f.property.2.1 _ v hv]
  have he : f.val (u⁻¹*t⁻¹) = f.val t⁻¹ :=
    congrArg (fun x : G.Induced W i => x.val t⁻¹) (hu u h)
  rw [he, ← one_mul t⁻¹, f.property.2.2 _ t ht, hz, mul_zero]

/-- A normalized invariant section of the indicated weight. -/
structure NormalSection (W : Weights K (G.Point K) Λ) (i : Λ) where
  f : G.Induced W i
  norm : f.val 1 = 1
  fixed : ∀ u ∈ W.upper, inducedAct W i u f = f

namespace NormalSection
variable (s : NormalSection W i)

theorem nonzero : s.f ≠ 0 := by
  intro h
  have h' : (0 : K) = 1 := by rw [← s.norm, h]; rfl
  exact zero_ne_one h'

theorem line (cell : OppositeCell W) (x : G.Induced W i)
    (h : ∀ u ∈ W.upper, inducedAct W i u x = x) : x = x.val 1 • s.f := by
  apply sub_eq_zero.mp
  apply cell.zero
  · intro u hu
    rw [map_sub, map_smul, s.fixed _ hu, h _ hu]
  · change x.val 1 - x.val 1 * s.f.val 1 = 0
    rw [s.norm, mul_one, sub_self]

theorem highest (cell : OppositeCell W)
    (normalizes : ∀ t ∈ W.torus, ∀ u ∈ W.upper, t⁻¹*u*t ∈ W.upper) :
    W.Highest (inducedAct W i) i s.f := by
  refine ⟨fun t ht => ?_,s.fixed⟩
  have hu : ∀ u ∈ W.upper, inducedAct W i u (inducedAct W i t s.f) = inducedAct W i t s.f := by
    intro u h
    have he : u*t = t*(t⁻¹*u*t) := by simp [mul_assoc]
    rw [← mul_apply_eq_comp, ← map_mul, he, map_mul, mul_apply_eq_comp,
      s.fixed _ (normalizes t ht u h)]
  have he : (inducedAct W i t s.f).val 1 = W.χ i t := by
    rw [inducedAct_apply, mul_one, ← one_mul t⁻¹, s.f.property.2.2 _ t ht, s.norm, mul_one]
  exact (s.line cell _ hu).trans (congrArg (· • s.f) he)

end NormalSection

theorem BorelDense.nonzero (dense : BorelDense W Y) {a : A} (ha : a ∈ Y)
    (hne : a ≠ 0) (hi : W.Highest G.regularL i a) : G.ε a ≠ 0 := by
  intro h
  apply hne
  apply dense _ ha
  intro u hu t ht
  rw [← G.regular_left, hi.2 u hu]
  have he := G.regular_left a t 1
  rw [mul_one, G.regular_one, (W.mem_eig _).mp hi.1 t ht, map_smul, h, smul_zero] at he
  exact he.symm

variable [CharP K 2]

theorem highest_root [IsReduced A] (perfect : ∀ x : K, ∃ y, y^2 = x)
    (d : W.Split G.regularL) {a : A} (hne : a^2 ≠ 0) (hi : W.Highest G.regularL i (a^2)) :
    ∃ j, W.Highest G.regularL j a ∧ ∀ t ∈ W.torus, W.χ i t = W.χ j t ^ 2 := by
  let := G.coordinate_char
  have hn : a ≠ 0 := fun h => hne (by rw [h, zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨j,hj⟩ := d.exists_proj hn
  have sem : ∀ t ∈ W.torus, ∀ r : K, r^2 = W.χ i t →
      G.regularL t a = r • a := by
    intro t ht r hr
    apply frobenius_inj A 2
    rw [frobenius_def, frobenius_def, regularL_apply, ← map_pow, smul_pow, hr]
    exact (W.mem_eig _).mp hi.1 t ht
  have he : ∀ t ∈ W.torus, G.regularL t a = W.χ j t • a ∧ W.χ i t = W.χ j t ^ 2 := by
    intro t ht
    obtain ⟨r,hr⟩ := perfect (W.χ i t)
    have hp := d.torus_proj ht j a
    rw [sem t ht _ hr, map_smul] at hp
    have h : r = W.χ j t := smul_left_injective K hj hp
    exact ⟨h ▸ sem t ht _ hr, h ▸ hr.symm⟩
  refine ⟨j,⟨fun t ht => (he t ht).1,fun u hu => ?_⟩,fun t ht => (he t ht).2⟩
  apply frobenius_inj A 2
  rw [frobenius_def, frobenius_def, regularL_apply, ← map_pow]
  exact hi.2 u hu

omit [CharP K 2] in
/-- A nonzero highest vector with nonzero value at the identity has
trivial character on the subgroup detected there. -/
theorem highest_trivial {a : A} (ha : a ∈ Y)
    (hi : W.Highest G.regularL i a) (hne : G.ε a ≠ 0) (t : G.Point K)
    (ht : t ∈ baseTorus W Y) : W.χ i t = 1 := by
  have he := G.regular_left a t 1
  rw [mul_one, ht.2 a ha, G.regular_one, (W.mem_eig _).mp hi.1 t ht.1, map_smul,
    smul_eq_mul] at he
  exact mul_right_cancel₀ hne (he.trans (one_mul _).symm)

theorem orbit_peaks [IsReduced A] (perfect : ∀ x : K, ∃ y, y^2 = x)
    {d : W.Split G.regularL} (up : d.Raises) (r : Doubled W)
    (stable : Weights.Stable G.regularL Y) (dense : BorelDense W Y)
    (hsq : ∀ a ∈ Y, a ∈ squares K A)
    (cover : ∀ j, (∃ b : A, b ≠ 0 ∧ W.Highest G.regularL j b) →
      (∀ t ∈ baseTorus W Y, W.χ j t = 1) → ∃ n l, j = r.half n l) :
    d.Peaks r.toRows Y G.ε.toLinearMap := by
  refine ⟨stable,up,fun i a ha hn hi => ?_⟩
  have he := dense.nonzero ha hn hi
  refine ⟨he, ?_⟩
  obtain ⟨b,rfl⟩ := squares_root perfect (hsq a ha)
  obtain ⟨j,hj,hχ⟩ := highest_root perfect d hn hi
  have hb : b ≠ 0 := fun h => hn (by rw [h, zero_pow (by decide : 2 ≠ 0)])
  have ht : ∀ t ∈ baseTorus W Y, W.χ j t = 1 := by
    intro t h
    apply frobenius_inj K 2
    rw [frobenius_def, frobenius_def, ← hχ t h.1, highest_trivial ha hi he t h, one_pow]
  obtain ⟨n,l,rfl⟩ := cover j ⟨b,hb,hj⟩ ht
  refine ⟨n,l, ?_⟩
  by_contra h
  obtain ⟨t,ht,hne⟩ := W.separate h
  exact hne ((hχ t ht).trans (r.double n l t ht).symm)

end
end CharTwo.AffineGroup
