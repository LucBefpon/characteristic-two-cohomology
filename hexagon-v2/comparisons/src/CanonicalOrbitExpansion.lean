import CanonicalOrbitSlice

/-!
# The full finite dual

Every polynomial-linear map is a finite sum of local dual pieces.
For each homogeneous input only the monomials in one polynomial can
contribute. Finitely many parameter-module generators suffice to
make the sum work everywhere.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex.Regular
open CharTwo.Vertex.Duality
open CharTwo.Vertex.Injective
open MvPolynomial
open CharTwo.Canonical.Ambient (parameters parameters_eval paramInternal wt_const)
open PhaseTwo.ManuscriptVolume (Dilated Perfect Shift)
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K R σ : Type} [Field K] [CommRing R] [Algebra K R] [Fintype σ]
    {U : IndexedAlgebra K R ℤ} {r : σ → R}
    {d n m l : ℕ} {j k q : ℤ} {x a : R}
    [Algebra (MvPolynomial σ K) R] [IsScalarTower K (MvPolynomial σ K) R]
    (hr : ∀ p, algebraMap (MvPolynomial σ K) R p = aeval r p)
    [IsNoetherianRing R] (M : Residues U r Finset.univ d n)
    (L : Internal U) (hs : Vertex.Free.System K (Degree U) d r)

include hr in
theorem finite_expansion [Module.Finite (MvPolynomial σ K) R]
    (f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K) :
    ∃ (S : Finset ℤ) (w : ∀ j, Omega U n j), (∑ j ∈ S, dual M L hs hr (w j)) = f := by
  classical
  choose w hw using slice_exists hr M L hs f
  let index (i : ℤ) (b : σ →₀ ℕ) := (d:ℤ)*Finsupp.degree b + (d:ℤ)*n-i
  have bounded (x : R) : ∃ S : Finset ℤ, ∀ T : Finset ℤ, S ⊆ T →
      (∑ j ∈ T, dual M L hs hr (w j)) x = f x := by
    obtain ⟨I,hI⟩ := L.decompose x
    refine ⟨I.biUnion (fun i => (f (L.proj i x)).support.image (index i)),?_⟩
    intro T hT
    rw [← hI,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply MvPolynomial.ext
    intro b
    rw [LinearMap.sum_apply,MvPolynomial.coeff_sum]
    have piece (j : ℤ) : (dual M L hs hr (w j) (L.proj i x)).coeff b =
        if j = index i b then (f (L.proj i x)).coeff b else 0 := by
      rw [hw,L.on_pure (L.homogeneous i x)]
      unfold index
      split
      · rw [ite_eq_left (by omega)]
      rw [map_zero,ite_eq_right (by omega)]
      rfl
    simp only [piece,Finset.sum_ite_eq']
    split
    · rfl
    next h =>
      by_contra hz
      exact h (hT (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr
        ⟨b,MvPolynomial.mem_support_iff.mpr (Ne.symm hz),rfl⟩⟩))
  choose support hsupport using bounded
  obtain ⟨T,hT⟩ := Module.Finite.fg_top (R := MvPolynomial σ K) (M := R)
  refine ⟨T.biUnion support,w,LinearMap.ext_on hT ?_⟩
  intro x hx
  exact hsupport x _ (fun _ hz => Finset.mem_biUnion.mpr ⟨x,hx,hz⟩)

omit [IsScalarTower K (MvPolynomial σ K) R] in
include hr in
theorem detect_multiplier (w : Omega U n j) (hw : Generates w) (a : R)
    (ha : ∀ z, dual M L hs hr w (a*z) = 0) : a = 0 := by
  have vanish (i : ℤ) : dual M L hs hr (omegaMul (L.projection i a) w) = 0 := by
    apply LinearMap.ext
    intro z
    rw [dual_mul,LinearMap.zero_apply]
    change dual M L hs hr w (L.proj i a * z) = 0
    obtain ⟨T,hT⟩ := L.decompose z
    rw [← hT,Finset.mul_sum,map_sum]
    apply Finset.sum_eq_zero
    intro k _
    apply MvPolynomial.ext
    intro b
    have he := L.homogeneous k z
    rw [dual_apply,recover_coeff,recoverCoeff_proj,mul_comm (L.proj i a),L.times he,
      L.on_pure (L.homogeneous i a)]
    split
    · next h =>
        rw [← h,← L.times he,mul_comm _ a,← recoverCoeff_proj,← recover_coeff,← dual_apply M L hs hr,ha]
    rw [mul_zero,map_zero]
    rfl
  obtain ⟨T,hT⟩ := L.decompose a
  rw [← hT]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : omegaMul (L.projection i a) w = 0 := by
    apply dual_injective M L hs hr
    rw [vanish]
    apply LinearMap.ext
    intro z
    apply MvPolynomial.ext
    intro b
    rfl
  have hv : L.projection i a = 0 := (hw i).1 (hz.trans (map_zero (hw.equiv i)).symm)
  exact congrArg Subtype.val hv

include hr in
theorem dual_perfect [Module.Finite (MvPolynomial σ K) R]
    {w : Omega U n j} (hw : Generates w) : Perfect (dual M L hs hr w) := by
  intro f
  obtain ⟨T,v,h⟩ := finite_expansion hr M L hs f
  have exists_a (q : ℤ) : ∃ a : R, ∀ z,
      dual M L hs hr w (a*z) = dual M L hs hr (v q) z := by
    obtain ⟨i,rfl⟩ : ∃ i, q = i+j := ⟨q-j,(sub_add_cancel _ _).symm⟩
    obtain ⟨a,ha⟩ := (hw i).2 (v (i+j))
    exact ⟨a.val,fun z => by rw [← ha,dual_mul]⟩
  choose a ha using exists_a
  have hb (z : R) : dual M L hs hr w ((∑ i ∈ T, a i)*z) = f z := by
    rw [Finset.sum_mul,map_sum,← h,LinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => ha i z)
  refine ⟨_,hb,fun b hc => sub_eq_zero.mp (detect_multiplier hr M L hs w hw _ ?_)⟩
  intro z
  rw [sub_mul,map_sub,hb,hc,sub_self]

#print axioms CanonicalOrbit.dual_perfect
#print axioms CanonicalOrbit.finite_expansion
#print axioms CanonicalOrbit.detect_multiplier

end CanonicalOrbit
