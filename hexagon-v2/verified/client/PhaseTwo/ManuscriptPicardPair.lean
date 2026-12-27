import Mathlib.RingTheory.ClassGroup.Basic

/-!
# Multiplication in a pair of inverse fractional ideals

We work with the invertible submodules of the fraction field.
Their product pairing is an R-valued matrix of rank one. A global
factorization over R trivializes the original ideal.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

variable {I J : Submodule R L}

def pair (h : I*J = 1) (x : I) (y : J) : R :=
  (Submodule.mem_one.mp (show x.val * y.val ∈ (1 : Submodule R L) from
    h ▸ Submodule.mul_mem_mul x.property y.property)).choose

omit [IsFractionRing R L] in
theorem pair_map (h : I*J = 1) (x : I) (y : J) :
    algebraMap R L (pair h x y) = x.val * y.val :=
  (Submodule.mem_one.mp (show x.val * y.val ∈ (1 : Submodule R L) from
    h ▸ Submodule.mul_mem_mul x.property y.property)).choose_spec

theorem pair_rank (h : I*J = 1) (x x' : I) (y y' : J) :
    pair h x y' * pair h x' y = pair h x' y' * pair h x y := by
  apply IsFractionRing.injective R L
  simp only [map_mul,pair_map]
  ring

theorem pair_smul (h : I*J = 1) (x : I) (y : J) (r : R) :
    pair h (r • x) y = r * pair h x y := by
  apply IsFractionRing.injective R L
  rw [map_mul,pair_map,pair_map,Submodule.coe_smul_of_tower,Algebra.smul_def,mul_assoc]

theorem pair_nonzero {S : Type} [CommRing S] [Nontrivial S] (h : I*J = 1) (f : R →+* S) :
    ∃ (x : I) (y : J), f (pair h x y) ≠ 0 := by
  by_contra! hall
  have he : ∀ a ∈ I*J, ∃ b, algebraMap R L b = a ∧ f b = 0 := by
    intro a ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      exact ⟨_,pair_map h ⟨x,hx⟩ ⟨y,hy⟩,hall _ _⟩
    · intro x y hx hy
      obtain ⟨b,rfl,hb⟩ := hx
      obtain ⟨c,rfl,hc⟩ := hy
      exact ⟨b+c,map_add _ _ _,by rw [map_add,hb,hc,zero_add]⟩
  obtain ⟨b,hb,hb'⟩ := he 1 (by rw [h]; exact Submodule.one_le.mp le_rfl)
  have e : b = 1 := IsFractionRing.injective R L (hb.trans (map_one _).symm)
  rw [e,map_one] at hb'
  exact one_ne_zero hb'

omit [IsFractionRing R L] in
theorem mem_of_mul_mem (h : I*J = 1) (z : L)
    (hz : ∀ y : J, z * y.val ∈ (1 : Submodule R L)) : z ∈ I := by
  have he : ∀ a ∈ I*J, z*a ∈ I := by
    intro a ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      obtain ⟨b,hb⟩ := Submodule.mem_one.mp (hz ⟨y,hy⟩)
      have hm := I.smul_mem b hx
      rw [Algebra.smul_def,hb] at hm
      rw [mul_comm x,← mul_assoc z y x]
      exact hm
    · intro x y hx hy
      rw [mul_add]
      exact I.add_mem hx hy
  simpa only [mul_one] using he 1 (by rw [h]; exact Submodule.one_le.mp le_rfl)

theorem principal [Nontrivial R] (h : I*J = 1) {u : I → R} {v : J → R}
    (hf : ∀ i j, pair h i j = u i * v j) : I.IsPrincipal := by
  obtain ⟨x,y,he⟩ := pair_nonzero h (RingHom.id R)
  have hp : ∀ i j, (i : I).val * (j : J).val =
      algebraMap R L (u i) * algebraMap R L (v j) := by
    intro i j
    rw [← pair_map h,hf,map_mul]
  have hm : x.val * y.val ≠ 0 := by
    rw [← pair_map h]
    exact fun hz => he (IsFractionRing.injective R L (hz.trans (map_zero _).symm))
  have hy := right_ne_zero_of_mul hm
  rw [hp] at hm
  have hu := left_ne_zero_of_mul hm
  let z := x.val / algebraMap R L (u x)
  have hz (j : J) : z * j.val = algebraMap R L (v j) := by
    dsimp only [z]
    rw [div_mul_eq_mul_div,hp,mul_div_cancel_left₀ _ hu]
  refine ⟨⟨z,le_antisymm ?_ (Submodule.span_singleton_le_iff_mem _ _ |>.mpr
    (mem_of_mul_mem h z (fun j => Submodule.mem_one.mpr ⟨_,(hz j).symm⟩)))⟩⟩
  intro t ht
  refine Submodule.mem_span_singleton.mpr ⟨u ⟨t,ht⟩,?_⟩
  rw [Algebra.smul_def]
  apply mul_right_cancel₀ hy
  rw [mul_assoc,hz]
  exact (hp ⟨t,ht⟩ y).symm

end PhaseTwo.ManuscriptPicard
