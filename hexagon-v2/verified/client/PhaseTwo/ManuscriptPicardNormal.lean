import PhaseTwo.ManuscriptPicardSmooth
import CharTwo.SmoothNormal
import CharTwo.CentralProduct
import CharTwo.ScalarReductive

/-!
# Normality of the smooth groups in the Springer presentation

The denominator-ideal argument is from `CharTwo.SmoothNormal`. All
uses below are for the product of a group with a unipotent subgroup
or a Borel subgroup, in the arbitrary-characteristic part of §10.3.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup CharTwo.Cartier
open scoped nonZeroDivisors

namespace Parts

variable {p : ℕ} {A : Type} [CommRing A] (C : Parts p A)

def Stable (J : Ideal A) : Prop := ∀ i, ∀ x ∈ J, C.part i x ∈ J

variable [Fact p.Prime]

theorem stable_le_square {J : Ideal A} (hJ : C.Stable J) : J ≤ J * J := by
  intro a ha
  obtain ⟨s, hs⟩ := C.recover a
  rw [← hs s le_rfl]
  apply Ideal.sum_mem
  intro i _
  have h := hJ i a ha
  apply (J * J).mul_mem_right
  rw [← sq J]
  exact Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le (Ideal.pow_mem_pow h _)

theorem stable_idempotent [IsNoetherianRing A] {J : Ideal A} (hJ : C.Stable J) :
    ∃ e ∈ J, IsIdempotentElem e ∧ ∀ x ∈ J, e * x = x := by
  obtain ⟨e, he, h⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul J J
    (Ideal.fg_of_isNoetherianRing J) (C.stable_le_square hJ)
  exact ⟨e, he, h e he, h⟩

theorem stable_trivial [IsNoetherianRing A]
    (h : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1)
    {J : Ideal A} (hJ : C.Stable J) : J = ⊥ ∨ J = ⊤ := by
  obtain ⟨e, he, hi, hx⟩ := C.stable_idempotent hJ
  rcases h e hi with rfl | rfl
  · left
    exact bot_unique fun x h => (hx x h).symm.trans (zero_mul x)
  · exact Or.inr ((Ideal.eq_top_iff_one _).mpr he)

theorem ann_stable (x : A) : C.Stable (ann x) := by
  intro i y hy
  change x * y = 0 at hy
  change x * C.part i y = 0
  have h : x ^ p = x ^ (p-1) * x := by rw [← pow_succ,Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  rw [← C.project,h,mul_assoc,hy,mul_zero,map_zero]

include C

theorem domain [IsNoetherianRing A] [Nontrivial A]
    (h : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) : IsDomain A := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, inferInstance⟩
  intro x y hxy
  rcases C.stable_trivial h (C.ann_stable x) with hx | hx
  · change y ∈ ann x at hxy
    rw [hx] at hxy
    exact Or.inr hxy
  · have he : x * 1 = 0 := show (1 : A) ∈ ann x from hx.symm ▸ Submodule.mem_top
    exact Or.inl ((mul_one x).symm.trans he)


variable {L : Type} [Field L] [Algebra A L] [IsDomain A] [IsFractionRing A L]

omit [Fact p.Prime] in
theorem project_fraction (i : C.Index) (a : A) (z : L)
    (h : IsLocalization.IsInteger A (a • z ^ p)) :
    IsLocalization.IsInteger A (C.part i a • z) := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective A z
  have hne : algebraMap A L y ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp (nonZeroDivisors.ne_zero hy)
  rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero p hne)] at hb
  have he : y ^ p * b = x ^ p * a := by
    apply IsFractionRing.injective A L
    rw [map_mul, map_pow, mul_comm, hb, map_mul, map_pow, mul_comm]
  have hp := congrArg (C.part i) he
  rw [C.project, C.project] at hp
  refine ⟨C.part i b, ?_⟩
  rw [Algebra.smul_def, ← mul_div_assoc, eq_div_iff hne, ← map_mul, ← map_mul,
    mul_comm, hp, mul_comm]

omit [Fact p.Prime] in
theorem denominators_stable (z : L) : C.Stable (denominators A z) := by
  intro i a ha n
  apply C.project_fraction
  rw [← pow_mul]
  exact ha _

include C in
theorem integrallyClosed [IsNoetherianRing A] : IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro z hz
  have h := C.stable_trivial (fun _ he => he.eq_zero_or_one) (C.denominators_stable z)
  have htop := h.resolve_left (denominators_ne_bot hz)
  have h1 : ∀ n : ℕ, IsLocalization.IsInteger A ((1 : A) • z ^ n) :=
    (Ideal.eq_top_iff_one _).mp htop
  have h' := h1 1
  rw [one_smul, pow_one] at h'
  exact h'


end Parts

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B}

structure SmoothConnected (G : AffineGroup K A) : Prop where
  smooth : G.Smooth
  connected : G.GeometricallyConnected

namespace SmoothConnected

theorem extend (L : Type) [Field L] [Algebra K L] (h : SmoothConnected G) :
    SmoothConnected (G.extendField L) :=
  ⟨Smooth.extendField (G := G) L h.smooth,h.connected.extendField L⟩

theorem product (h : SmoothConnected G) (k : SmoothConnected H) :
    SmoothConnected (prodGroup G H) :=
  ⟨prodGroup_smooth (G₁ := G) (G₂ := H) h.smooth k.smooth,
    fun L _ _ _ => prodGroup_connected (h.connected L) (k.connected L)⟩

variable [Algebra.FiniteType K A]

theorem domain (p : ℕ) [Fact p.Prime] [CharP K p] (h : SmoothConnected G) : IsDomain A := by
  let := G.nontrivial_ring
  let := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨d⟩ := smooth_parts (G := G) p h.smooth
  exact d.domain h.connected.idempotent

theorem normal (p : ℕ) [Fact p.Prime] [CharP K p] (h : SmoothConnected G) :
    IsIntegrallyClosed A := by
  let := h.domain p
  let := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨d⟩ := smooth_parts (G := G) p h.smooth
  exact d.integrallyClosed

end SmoothConnected
end PhaseTwo.ManuscriptPicard.Unipotent
