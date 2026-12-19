import CharTwo.SymbolIntegralWeights
import CharTwo.SymbolCoefficientIndependence

/-!
# Rational matrix coefficients in a bounded two-sided stage

At a point z the left character projection of a matrix coefficient
pairs its functional with the opposite character projection of z acting
on its vector. The right character projection simply acts on the vector.
The argument works for arbitrary rational representations, even when
the space is infinite dimensional.
-/
namespace CharTwo.AffineGroup
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A M : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r : ℕ}
  (T : G.Torus r) (ht : Lattice r → ℤ)

namespace Torus

theorem rationalSplit (V : G.Representation M) :
    (T.weightData ht).Split V.onPoints := by
  intro x
  obtain ⟨S,v,he,hz,hv⟩ := T.eigen_expansion V x
  refine ⟨S,v,?_,hz,hv⟩
  rintro i _ ⟨u,rfl⟩
  exact (he i u).trans (congrArg (· • v i) (T.χ_apply _ _).symm)

theorem sum_character {π : Action K (G.Point K) M} (s : (T.weightData ht).Split π)
    (x : M) (f : M →ₗ[K] K) (U : Finset (Lattice r)) (hu : s.support x ⊆ U)
    (t : TorusPoints K r) :
    ∑ i ∈ U, (character i t : K) • f (s.proj i x) = f (π (T.τ t) x) := by
  have he : ∑ i ∈ U, s.proj i x = x :=
    (Finset.sum_subset hu (fun _ _ h => s.zero_outside h)).symm.trans (s.sum_proj _)
  conv_rhs => rw [← he,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := ((T.weightData ht).mem_eig _).mp (s.weight_proj i x) (T.τ t) ⟨t,rfl⟩
  change _ = T.χ i _ • _ at h
  rw [h,T.χ_apply,map_smul]

end Torus

namespace Representation
variable (V : G.Representation M) (f : M →ₗ[K] K) (x : M)

omit [Infinite K] in
theorem regular_coeff (g : G.Point K) : G.regular (V.coeff f x) g = f (V.onPoints g x) :=
  V.coeff_eval f (G.pointDual g) x

theorem coeff_left_point (i : Lattice r) (z : G.Point K) :
    G.regular ((T.torusSplit ht).proj i (V.coeff f x)) z =
      f ((T.rationalSplit ht V).proj (-i) (V.onPoints z x)) := by
  classical
  let d := T.torusSplit ht
  let s := T.rationalSplit ht V
  let a := V.coeff f x
  let y := V.onPoints z x
  let U := insert i (d.support a ∪ (s.support y).image (-·))
  have hl : d.support a ⊆ U := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hr : s.support y ⊆ U.image (-·) := by
    intro j hj
    exact Finset.mem_image.mpr ⟨-j,Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hj)),neg_neg _⟩
  apply coefficient_eq (K := K) U (fun j => z.eval.toLinearMap (d.proj j a))
    (fun j => f (s.proj (-j) y)) _ i (Finset.mem_insert_self _ _)
  intro t
  have he := T.sum_character ht s y f (U.image (-·)) hr t⁻¹
  rw [Finset.sum_image (fun _ _ _ _ e => neg_injective e)] at he
  simp only [character_neg,character_inv,inv_inv] at he
  rw [he,T.sum_character ht d a z.eval.toLinearMap U hl t]
  change G.regular (G.regularL (T.τ t) (V.coeff f x)) z =
    f (V.onPoints (T.τ t⁻¹) (V.onPoints z x))
  rw [regular_left,regular_coeff,map_mul,mul_apply_eq_comp,map_inv T.τ]

variable (sep : Function.Injective G.regular)
include sep

omit [Infinite K] in
theorem coeff_right (g : G.Point K) :
    V.coeff f (V.onPoints g x) = G.regularR g (V.coeff f x) := by
  apply sep
  funext z
  rw [regular_right,regular_coeff,regular_coeff,map_mul,mul_apply_eq_comp]

omit [Infinite K] in
theorem coeff_both (g h : G.Point K) :
    G.biaction (g,h) (V.coeff f x) = V.coeff (f.comp (V.onPoints g⁻¹)) (V.onPoints h x) := by
  apply sep
  funext z
  rw [biaction_regular,regular_coeff,regular_coeff,LinearMap.comp_apply,map_mul,map_mul,
    mul_apply_eq_comp,mul_apply_eq_comp]

theorem coeff_proj (i j : Lattice r) (z : G.Point K) :
    G.regular ((IntegralHopf.biSplit T ht).proj (i,j) (V.coeff f x)) z =
      f ((T.rationalSplit ht V).proj (-i) (V.onPoints z ((T.rationalSplit ht V).proj j x))) := by
  have hr := (T.rationalSplit ht V).natural (right_split (T.torusSplit ht))
    (V.coeff f) (fun g _ y => V.coeff_right f y sep g) j x
  rw [G.commutesLR.proj_apply (T.units ht) (T.torusSplit ht) (right_split (T.torusSplit ht)),
    ← hr, coeff_left_point]

theorem coeff_stage {m n : ℤ}
    (hw : ∀ i y, y ∈ (T.weightData ht).eig V.onPoints i → y ≠ 0 → ht i ≤ n ∧ ht (-i) ≤ m) :
    V.coeff f x ∈ (IntegralHopf.biSplit T ht).level (m+n) := by
  rintro ⟨g,h⟩ ⟨i,j⟩ hij
  change m+n < ht i + ht j at hij
  rw [V.coeff_both f x sep]
  apply sep
  funext z
  rw [coeff_proj T ht _ _ _ sep,map_zero,Pi.zero_apply]
  let s := T.rationalSplit ht V
  have hz (a : Lattice r) (y : M) (ha : n < ht a ∨ m < ht (-a)) : s.proj a y = 0 := by
    by_contra h
    have hn := hw a _ (s.weight_proj a y) h
    omega
  by_cases hj : n < ht j
  · rw [hz j _ (Or.inl hj),map_zero,map_zero,map_zero]
  · rw [hz (-i) _ (Or.inr (by rw [neg_neg]; omega)),map_zero]

end Representation
end
end CharTwo.AffineGroup
