import CharTwo.MiddleSplit
import CharTwo.HeightSquares
import CharTwo.SymbolOrbitLimit
import CharTwo.SmoothDomain
import Extension.FaceData

/-!
# A canonical splitting section in characteristic two

Starting from the existing normalized trace calculation, project the section
to left weight zero. Its square is the product of a highest section at the
sum of the positive roots and a section of the opposite weight. Reflection
in a simple root bounds the root subgroup degrees of the two factors.
This needs no character representing half the sum of the positive roots.
-/

namespace LeviCheck.Canonical
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Extension.FaceData
open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {a b i j : F.P} {x y z : A}

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem proj_mul (hx : x ∈ d.weights.eig G.regularL i) (y : A) (b : F.P) :
    d.regular_split.proj b (x * y) = x * d.regular_split.proj (b - i) y := by
  let s := d.regular_split
  rw [← s.sum_proj y, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hw := s.weight_proj j y
  have hm := SectionData.left_mul hx hw
  by_cases he : b = i + j
  · rw [he, add_sub_cancel_left, s.proj_same hm, s.proj_same hw]
  · rw [s.proj_other he hm, s.proj_other (show b - i ≠ j from
      fun h => he ((sub_eq_iff_eq_add'.mp h))) hw, mul_zero]

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem one_weight (d : F.Data) : (1 : A) ∈ d.weights.eig G.regularL 0 := by
  rintro _ ⟨t,rfl⟩
  change Arc.leftPull (F.T.τ t) 1 = F.T.χ 0 (F.T.τ t) • (1 : A)
  rw [map_one, F.T.χ_apply, character_zero, Units.val_one, one_smul]

/-- A left torus-fixed trace-one section whose square has extremal factors. -/
theorem exists_extremal_square (red : G.Reductive) (d : F.Data) (q : d.SectionData)
    (h : q.parameters.RootSpaces) (hr : d.NoDouble) (hc : F.T.SelfCentralizing) :
    ∃ z : A, z ∈ d.inducedSpace d.rootSum ∧ q.parameters.traceOp z = 1 ∧
      z ∈ d.weights.eig G.regularL 0 ∧ ∃ y ∈ d.inducedSpace d.rootSum,
        y ∈ d.weights.eig G.regularL (-d.rootSum) ∧ z ^ 2 = q.highestRho h * y := by
  let _ := red.domain
  obtain ⟨u,v,hu,hv,hvu,ht,-⟩ := q.trace_one h hr hc red.smooth
  have hsq : u ^ 2 = q.highestRho h * v := by
    apply h.chart_injective hc (x := u ^ 2)
      (by rw [sq]; exact inducedSpace_mul hu hu) (inducedSpace_mul (q.highestRho_mem h) hv)
    rw [map_pow, map_mul, SectionData.highestRho, q.topSection_chart, one_mul, hvu]
  let s := d.regular_split
  have hproj (w : A) (hw : w ∈ d.inducedSpace d.rootSum) (j : F.P) :
      s.proj j w ∈ d.inducedSpace d.rootSum :=
    s.proj_mem (fun t _ => d.inducedSpace_stable _ t) hw j
  refine ⟨s.proj 0 u, hproj u hu _, ?_, s.weight_proj _ _, s.proj (-d.rootSum) v,
    hproj v hv _, s.weight_proj _ _, ?_⟩
  · rw [s.natural s q.parameters.traceOp (fun g _ => q.parameters.trace_left q.separates g),
      ht, s.proj_same (one_weight d)]
  · have hw : q.highestRho h ∈ d.weights.eig G.regularL d.rootSum :=
      (q.topSection_high (q.rhoIndex h)).1
    rw [← d.regular_proj_square, hsq, proj_mul hw, zero_add, zero_sub]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem regularL_ne (g : G.Point K) (hx : x ≠ 0) : G.regularL g x ≠ 0 := by
  intro hz
  have hh := congrArg (G.regularL g⁻¹) hz
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_zero] at hh
  exact hx hh

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem height_bounds (q : d.SectionData) (hx : x ∈ d.inducedSpace i)
    (hw : x ∈ d.weights.eig G.regularL j) (hn : x ≠ 0) :
    -d.height i ≤ d.height j ∧ d.height j ≤ d.height i := by
  have hc := q.parameters.contracts q.positive
  have low := inducedSpace_height q.big hc (d.inducedSpace_stable _ q.representative.n _ hx)
    (q.representative.weight hw) (regularL_ne _ hn)
  rw [q.opposes.reverses q.representative] at low
  exact ⟨by omega, inducedSpace_height q.big hc hx hw hn⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem path_affine (p : F.Parameter a) (ha : a ≠ 0)
    (hx : x ∈ d.weights.eig G.regularL i)
    (h : ∀ n : ℕ, 1 < n → d.regular_split.proj (ray i a n) (G.regularL (p.u 1) x) = 0) :
    ∃ b : A, ∀ t : K, G.regularL (p.u t) x = x + t • b := by
  let c := Path.Scaled.component d.regular_split i a p.path x
  refine ⟨c 1, fun t => ?_⟩
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro e
  obtain ⟨P,he,hP⟩ := p.scaled.coordinates d.regular_split (regular_coefficients G) ha hx e
  have hd : P.natDegree ≤ 1 := natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
    rw [← hP, Path.Scaled.component, p.path_at, h n hn, map_zero]
  have h0 := p.scaled.initial d.regular_split (regular_coefficients G) ha hx
  rw [map_sub, map_add, map_smul, ← p.path_at, ← he,
    eval_eq_sum_range' (show P.natDegree < 2 by omega), Finset.sum_range_succ,
    Finset.sum_range_one, ← hP, ← hP, h0, pow_zero, pow_one, mul_one,
    smul_eq_mul, mul_comm _ t, sub_self]

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem lowest_fixed (q : d.SectionData) (p : F.Parameter (-a)) (ha : a ∈ d.roots)
    (hy : y ∈ d.inducedSpace d.rootSum) (hw : y ∈ d.weights.eig G.regularL (-d.rootSum))
    (t : K) : G.regularL (p.u t) y = y := by
  by_cases h0 : y = 0
  · rw [h0,map_zero]
  have hp : 0 < d.linearHeight a := q.positive _ ha
  have hn : -a ≠ 0 := neg_ne_zero.mpr (fun h => by rw [h,map_zero] at hp; omega)
  rw [← p.path_at]
  apply Path.Scaled.Top.constant d.regular_split (regular_coefficients G) p.scaled hn hw
  constructor
  · rw [p.scaled.initial d.regular_split (regular_coefficients G) hn hw]
    exact h0
  intro n hn'
  let w := ray (-d.rootSum) (-a) n
  rw [Path.Scaled.component, p.path_at]
  have hm := d.regular_split.proj_mem (S := d.inducedSpace d.rootSum)
    (fun g _ => d.inducedSpace_stable _ g) (d.inducedSpace_stable _ (p.u 1) _ hy) w
  by_contra hne
  have hb := (height_bounds q hm (d.regular_split.weight_proj _ _) hne).1
  change -d.linearHeight d.rootSum ≤ d.linearHeight w at hb
  unfold w ray at hb
  rw [map_add, map_neg, map_zsmul, map_neg, smul_eq_mul, mul_neg] at hb
  have := mul_pos (show (0 : ℤ) < n by omega) hp
  omega

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem reflected_bounds (q : d.SectionData) (ha : a ∈ d.roots)
    (hx : x ∈ d.inducedSpace d.rootSum) (j : F.P) (hn : d.regular_split.proj j x ≠ 0) :
    -d.height d.rootSum ≤ d.height (d.rootReflection a j) ∧
      d.height (d.rootReflection a j) ≤ d.height d.rootSum := by
  have hm := d.regular_split.proj_mem (fun g _ => d.inducedSpace_stable _ g) hx j
  let r := q.parameters.root a ha
  exact height_bounds q (d.inducedSpace_stable _ r.n _ hm)
    (r.implements.weight (d.regular_split.weight_proj _ _)) (regularL_ne _ hn)

omit [Algebra.FiniteType K A] in
private theorem reflected_too_low (q : d.SectionData) (h : q.parameters.RootSpaces)
    (hr : d.NoDouble) (ha : a ∈ d.roots) (hs : a ∈ simpleRoots d.roots)
    (n : ℕ) (hn : 1 < n) :
    d.height (d.rootReflection a (ray 0 a n + ray 0 a n - d.rootSum)) < -d.height d.rootSum := by
  have hp : 0 < d.linearHeight a := q.positive _ ha
  have hδ : Lattice.pair d.rootSum (d.coroot a) = 2 := pair_sum_roots_simple h.support hr hs
  change d.linearHeight (d.rootReflection a _) < -d.linearHeight d.rootSum
  rw [ray, zero_add, map_sub, map_add, map_zsmul, d.reflection_neg a ha,
    d.reflection_apply, hδ, map_sub, map_add, map_zsmul, map_neg, map_sub,
    map_zsmul, smul_eq_mul, smul_eq_mul, mul_neg]
  have := mul_lt_mul_of_pos_right (show (1 : ℤ) < n by omega) hp
  omega

omit [Algebra.FiniteType K A] in
private theorem proj_action_zero [IsReduced A] (g : G.Point K) (j : F.P)
    (hx : x ∈ d.weights.eig G.regularL i) (hf : G.regularL g x = x)
    (hsq : z ^ 2 = x * y)
    (h : d.regular_split.proj (j + j - i) (G.regularL g y) = 0) :
    d.regular_split.proj j (G.regularL g z) = 0 := by
  apply eq_zero_of_pow_eq_zero (n := 2)
  rw [← d.regular_proj_square, G.regularL_apply, ← map_pow, hsq, map_mul,
    ← G.regularL_apply, hf, proj_mul hx, ← G.regularL_apply, h, mul_zero]

/-- Both simple-root orbit maps of a normalized section have degree at most one. -/
theorem exists_canonical (red : G.Reductive) (d : F.Data) (q : d.SectionData)
    (h : q.parameters.RootSpaces) (hr : d.NoDouble) (hc : F.T.SelfCentralizing) :
    ∃ z : A, z ∈ d.inducedSpace d.rootSum ∧ q.parameters.traceOp z = 1 ∧
      z ∈ d.weights.eig G.regularL 0 ∧
      ∀ a (ha : a ∈ d.roots), a ∈ simpleRoots d.roots →
        (∃ b : A, ∀ t : K, G.regularL ((q.parameters.root a ha).plus.u t) z = z + t • b) ∧
        (∃ b : A, ∀ t : K, G.regularL ((q.parameters.root a ha).minus.u t) z = z + t • b) := by
  let _ := red.domain
  obtain ⟨z,hz,ht,hw,y,hy,hwy,hsq⟩ := exists_extremal_square red d q h hr hc
  refine ⟨z,hz,ht,hw,fun a ha hs => ?_⟩
  let r := q.parameters.root a ha
  have ha0 : a ≠ 0 := fun e => by
    have hp := q.positive _ ha
    rw [e, d.height_zero] at hp
    omega
  have hh : d.weights.Highest G.regularL d.rootSum (q.highestRho h) :=
    q.topSection_high (q.rhoIndex h)
  constructor
  · apply path_affine r.plus ha0 hw
    intro n hn
    apply proj_action_zero _ _ hh.1 (hh.2 _ (r.positive 1)) hsq
    by_contra hne
    exact (reflected_too_low q h hr ha hs n hn).not_ge
      (reflected_bounds q ha (d.inducedSpace_stable _ (r.plus.u 1) _ hy) _ hne).1
  · apply path_affine r.minus (neg_ne_zero.mpr ha0) hw
    intro n hn
    apply proj_action_zero _ _ hwy (lowest_fixed q r.minus ha hy hwy 1)
      (hsq.trans (mul_comm _ _))
    by_contra hne
    have hb := (reflected_bounds q ha
      (d.inducedSpace_stable _ (r.minus.u 1) _ (q.highestRho_mem h)) _ hne).2
    have he : ray 0 (-a) n + ray 0 (-a) n - -d.rootSum =
        -(ray 0 a n + ray 0 a n - d.rootSum) := by
      simp only [ray, zero_add, smul_neg]
      abel
    rw [he, map_neg, Data.height, neg_pair] at hb
    have ht' := reflected_too_low q h hr ha hs n hn
    unfold Data.height at hb ht'
    omega

-- Private declarations are audited here while in scope.
#check @proj_mul
#print axioms proj_mul
#check @one_weight
#print axioms one_weight
#check @regularL_ne
#print axioms regularL_ne
#check @height_bounds
#print axioms height_bounds
#check @path_affine
#print axioms path_affine
#check @lowest_fixed
#print axioms lowest_fixed
#check @reflected_bounds
#print axioms reflected_bounds
#check @reflected_too_low
#print axioms reflected_too_low
#check @proj_action_zero
#print axioms proj_action_zero

end
end LeviCheck.Canonical
