import CanonicalOrbitDuality

/-!
# Projecting any polynomial functional onto local dual pieces

A homogeneous polynomial dual is already a single local functional.
For an arbitrary dual, first project the numerator before reading the
corner. This makes its homogeneity and its finite support checkable on
the input side.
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
theorem projected_residue (f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K) (j : ℤ) :
    ∃ w : Omega U n j, ∀ m : ℕ, 0 < m → ∀ x,
      w (fraction M L hs m (-j) x) =
        (f (L.proj (-j + shift d m n) x)).coeff (corner σ m) := by
  let F (m : ℕ) : R →ₗ[K] K :=
    (topCoeff f m).comp (⟨L.proj (-j + shift d m n),fun c x => L.smul c (-j + shift d m n) x⟩ : R →ₗ[K] R)
  have h (m : ℕ) (x : R) :
      F m x = topCoeff f m (L.proj (-j + shift d m n) x) := rfl
  apply realize M L hs (F := F)
  · intro m hm x
    have hg := L.prod (q := fun _ => (d : ℤ)) (u := r) Finset.univ hs.degree
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm,M.card] at hg
    rw [h,h,L.times hg,shift_next,show -j+(shift d m n+(d:ℤ)*n)-(d:ℤ)*n =
      -j+shift d m n by omega,topCoeff_step hr f m hm]
  · intro m hm x hx
    rw [h]
    exact topCoeff_kill hr f m hm _ (power_projection L hs.degree hx _)
  intro m _ x
  rw [h,h,L.fixed (L.homogeneous _ _)]

include hr in
theorem slice_exists (f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K) (j : ℤ) :
    ∃ w : Omega U n j, ∀ x b, (dual M L hs hr w x).coeff b =
      (f (L.proj ((d:ℤ)*Finsupp.degree b + ((d:ℤ)*n-j)) x)).coeff b := by
  obtain ⟨w,hw⟩ := projected_residue hr M L hs f j
  refine ⟨w,fun x b => ?_⟩
  let m := Finsupp.degree b+1
  let c := corner σ m-b
  have hm : 0 < m := Nat.succ_pos _
  have hu : b+c = corner σ m := choose_corner b
  have hd := complement_degree M.card hm hu d
  have hc := PhaseTwo.ManuscriptVolume.monomial_degree L hs.degree c
  rw [Nat.cast_mul] at hc
  rw [dual_apply,recover_coeff,recoverCoeff_eq M L hs w x hm hu,hw m hm,L.times hc,
    show -j+shift d m n-(d:ℤ)*Finsupp.degree c =
      (d:ℤ)*Finsupp.degree b + ((d:ℤ)*n-j) by omega,
    eval_mul hr,← hu,add_comm b c,coeff_monomial_mul,one_mul]

#print axioms CanonicalOrbit.slice_exists

end CanonicalOrbit
