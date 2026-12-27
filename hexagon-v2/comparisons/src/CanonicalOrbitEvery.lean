import CanonicalOrbitExpansion

/-!
# The same generator over every homogeneous parameter system

The comparison is determined on each section by a coefficient formula.
The polynomial weight and the denominator power are unrelated integers.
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

section
variable [Module.Finite (MvPolynomial σ K) R] {w : Omega U n j}

include hr in
theorem whole (hw : Generates w) :
    letI := hw.sectionModule L
    ∃ Φ : sections U n ≃ₗ[R] Coind (MvPolynomial σ K) R (MvPolynomial σ K),
      SectionMultiplication (hw.sectionModule L) ∧
      (∀ a x, Φ (hw.moduleEquiv L a) x = dual M L hs hr w (x*a)) ∧
      (∀ (z : sections U n) (q : ℤ) (x : R) b, (dual M L hs hr (z.val q) x).coeff b =
        (Φ z (L.proj ((d:ℤ)*Finsupp.degree b + ((d:ℤ)*n-q)) x)).coeff b) := by
  let := hw.sectionModule L
  let e := hw.moduleEquiv L
  let F := (dual_perfect hr M L hs hw).equiv
  let Φ := e.symm.trans F
  have h (a x : R) : Φ (e a) x = dual M L hs hr w (x*a) := by
    rw [show Φ = e.symm.trans F from rfl,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨Φ,hw.section_multiplication L,h,?_⟩
  intro z q x b
  obtain ⟨a,rfl⟩ := e.surjective z
  obtain ⟨i,rfl⟩ : ∃ i, q = i+j := ⟨q-j,(sub_add_cancel _ _).symm⟩
  rw [h,show (e a).val (i+j) = omegaMul (L.projection i a) w from
    hw.moduleEquiv_component L a i,dual_mul,dual_apply,dual_apply,
    recover_coeff,recover_coeff,recoverCoeff_proj,L.times (L.projection i a).property]
  rw [show (d:ℤ)*Finsupp.degree b + ((d:ℤ)*n-j) - i =
    (d:ℤ)*Finsupp.degree b + ((d:ℤ)*n-(i+j)) by omega]
  let q := (d:ℤ)*Finsupp.degree b + ((d:ℤ)*n-(i+j))
  have hp := L.homogeneous q x
  rw [recoverCoeff_proj M L hs w b (L.proj q x*a),L.times hp,
    show (d:ℤ)*Finsupp.degree b + ((d:ℤ)*n-j) - q = i by unfold q; omega]
  rw [mul_comm (L.proj q x)]
  rfl

end

variable {α : Kˣ → R ≃ₐ[K] R} (hα : ∀ i x, x ∈ U.space i ↔ ∀ c, α c x = (↑(c^i) : K) • x)

omit [Algebra (MvPolynomial σ K) R] [IsScalarTower K (MvPolynomial σ K) R]
    [IsNoetherianRing R] in
include hα L hs in
theorem shift_iff [IsDomain R] [CharP K 2] (hn : Fintype.card σ = n) :
    Shift α (Degree U) d r j ↔ ∃ w : Omega U n j, Generates w := by
  let := (aeval (R := K) r).toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial σ K) R := IsScalarTower.of_algebraMap_eq
    (fun c => ((aeval (R := K) r).commutes c).symm)
  let : Module.Finite (MvPolynomial σ K) R := hs.finite
  let := IsNoetherianRing.of_finite (MvPolynomial σ K) R
  obtain ⟨M⟩ := residues_exist L hs Finset.univ
  rw [Finset.card_univ,hn] at M
  refine ⟨shift_generator hα M L hs,?_⟩
  rintro ⟨w,hw⟩
  apply PhaseTwo.ManuscriptVolume.shift_of_generator hα hs
  rw [hn]
  exact ⟨_,dual_perfect (fun _ => rfl) M L hs hw,dual_degree hα (fun _ => rfl) M L hs w⟩

#print axioms CanonicalOrbit.whole
#print axioms CanonicalOrbit.shift_iff

end CanonicalOrbit
