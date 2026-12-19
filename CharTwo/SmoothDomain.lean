import CharTwo.SmoothLift
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Smooth connected groups have domain coordinate rings

For any ideal stable under a reconstructing family of Cartier operators
we have J = J². Nakayama supplies a generating idempotent. In particular,
annihilators are stable, and geometric connectedness excludes nontrivial
idempotents. This proof uses no classification of algebraic groups.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false

namespace Cartier
variable {A : Type} [CommRing A] (C : Cartier A)

def Stable (J : Ideal A) : Prop := ∀ i, ∀ x ∈ J, C.part i x ∈ J

theorem stable_le_square {J : Ideal A} (hJ : C.Stable J) : J ≤ J * J := by
  intro a ha
  obtain ⟨s, hs⟩ := C.recover a
  rw [← hs s le_rfl]
  apply Ideal.sum_mem
  intro i _
  have h := hJ i a ha
  rw [sq]
  exact (J * J).mul_mem_right _ (Ideal.mul_mem_mul h h)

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

/-- The annihilator of a single element. -/
def ann (x : A) : Ideal A where
  carrier := {y | x * y = 0}
  add_mem' {y z} hy hz := (mul_add x y z).trans ((congrArg₂ (· + ·) hy hz).trans (zero_add _))
  zero_mem' := mul_zero x
  smul_mem' c y h := (mul_left_comm x c y).trans ((congrArg (c * ·) h).trans (mul_zero _))

theorem ann_stable (x : A) : C.Stable (ann x) := by
  intro i y hy
  change x * y = 0 at hy
  change x * C.part i y = 0
  rw [← C.project, sq, mul_assoc, hy, mul_zero, map_zero]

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

theorem sq_injective : Function.Injective (fun x : A => x ^ 2) := by
  intro x y hxy
  have h (i : C.Index) : x * C.part i 1 = y * C.part i 1 := by
    rw [← C.project, ← C.project, show x ^ 2 = y ^ 2 from hxy]
  obtain ⟨s, hs⟩ := C.recover 1
  calc
    x = x * 1 := (mul_one _).symm
    _ = y * 1 := by
      conv_lhs => rhs; rw [← hs s le_rfl]
      conv_rhs => rhs; rw [← hs s le_rfl]
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [sq, ← mul_assoc, ← mul_assoc, h]
        simp only [mul_assoc]
    _ = y := mul_one _

theorem reduced : IsReduced A := by
  constructor
  rintro x ⟨n, hn⟩
  induction n with
  | zero =>
    rw [pow_zero] at hn
    exact (mul_one x).symm.trans ((congrArg (x * ·) hn).trans (mul_zero _))
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simpa using hn
    · apply ih
      apply C.sq_injective
      change (x ^ n) ^ 2 = 0 ^ 2
      rw [← pow_mul, pow_eq_zero_of_le (by omega : n + 1 ≤ n * 2) hn, sq, zero_mul]

end Cartier

namespace AffineGroup
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

theorem closed_vanishing {L : Type} [Field L] [Algebra K L] (a : A) :
    G.Closed {x : G.Point L | x.eval a = 0} := by
  intro x hx
  refine ⟨fun y => y.eval a, ⟨1, fun _ => a, fun _ => 1, ?_⟩, hx, fun _ h => h⟩
  intro y
  simp

include G in
theorem nontrivial_ring : Nontrivial A := by
  refine nontrivial_of_ne (0 : A) 1 fun h => zero_ne_one (α := K) ?_
  exact (map_zero G.ε).symm.trans ((congrArg G.ε h).trans (map_one _))

variable {G}

theorem GeometricallyConnected.idempotent_eval (hc : G.GeometricallyConnected)
    {e : A} (he : IsIdempotentElem e) (hε : G.ε e = 0)
    {L : Type} [Field L] [Algebra K L] [IsAlgClosed L] (x : G.Point L) : x.eval e = 0 := by
  let U := {x : G.Point L | x.eval e = 0}
  let V := {x : G.Point L | x.eval (1 - e) = 0}
  have hu : (Set.univ : Set (G.Point L)) ⊆ U ∪ V := by
    intro y _
    rcases (he.map y.eval).eq_zero_or_one with h | h
    · exact Or.inl h
    · exact Or.inr (show y.eval (1 - e) = 0 by rw [map_sub, map_one, h, sub_self])
  have hv : (Set.univ : Set (G.Point L)) ∩ U ∩ V = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro y ⟨⟨_, hy⟩, hy'⟩
    change y.eval (1 - e) = 0 at hy'
    rw [map_sub, map_one, show y.eval e = 0 from hy, sub_zero] at hy'
    exact one_ne_zero hy'
  rcases (hc L).2 U V (G.closed_vanishing _) (G.closed_vanishing _) hu hv with h | h
  · exact h (Set.mem_univ x)
  · have h' : (1 : G.Point L).eval (1 - e) = 0 := h (Set.mem_univ _)
    rw [map_sub, map_one, Point.one_eval, hε, map_zero, sub_zero] at h'
    exact (one_ne_zero h').elim

theorem GeometricallyConnected.idempotent_zero (hc : G.GeometricallyConnected)
    {e : A} (he : IsIdempotentElem e) (hε : G.ε e = 0) : e = 0 := by
  by_contra h
  have hne : Ideal.span {1 - e} ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    intro hu
    exact h (hu.mul_left_cancel (by rw [sub_mul, one_mul, show e * e = e from he, sub_self, mul_zero]))
  obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal _ hne
  let := Ideal.Quotient.field m
  let L := AlgebraicClosure (A ⧸ m)
  let x : G.Point L := ⟨(IsScalarTower.toAlgHom K (A ⧸ m) L).comp (Ideal.Quotient.mkₐ K m)⟩
  have hx : x.eval (1 - e) = 0 := by
    have hh : Ideal.Quotient.mkₐ K m (1 - e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hm' (Ideal.mem_span_singleton_self _))
    exact (congrArg (IsScalarTower.toAlgHom K (A ⧸ m) L) hh).trans (map_zero _)
  rw [map_sub, map_one, hc.idempotent_eval he hε, sub_zero] at hx
  exact one_ne_zero hx

theorem GeometricallyConnected.idempotent (hc : G.GeometricallyConnected)
    (e : A) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases (he.map G.ε).eq_zero_or_one with h | h
  · exact Or.inl (hc.idempotent_zero he h)
  · exact Or.inr (sub_eq_zero.mp (hc.idempotent_zero he.one_sub (by
      rw [map_sub, map_one, h, sub_self]))).symm

variable [CharP K 2] [Algebra.FiniteType K A]

theorem Smooth.reduced (s : G.Smooth) : IsReduced A := by
  obtain ⟨C⟩ := s.cartier
  exact C.reduced

theorem Smooth.domain (s : G.Smooth) (c : G.GeometricallyConnected) : IsDomain A := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let := G.nontrivial_ring
  obtain ⟨C⟩ := s.cartier
  exact C.domain c.idempotent

theorem Reductive.domain (h : G.Reductive) : IsDomain A := Smooth.domain h.smooth h.connected

end AffineGroup
end
end CharTwo
