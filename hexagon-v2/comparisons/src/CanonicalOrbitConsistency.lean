import CanonicalOrbitNormalization
import CanonicalOrbitEvery

/-!
# One comparison for all generators of a given degree

For the chosen parameters and local fraction model, use the full-dual
coefficient formula and the normalization on Cartier symbols. Both
conditions determine their respective comparisons uniquely.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex.Regular
open CharTwo.Vertex.Duality
open CharTwo.Vertex.Injective
open PhaseTwo.ManuscriptPicard (poly canonical)
open Commutator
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

omit [Fintype σ] [IsScalarTower K (MvPolynomial σ K) R] [IsNoetherianRing R] in
include L in
theorem projected_ext {d n : ℕ} {f g : R →ₗ[MvPolynomial σ K] MvPolynomial σ K}
    (h : ∀ (q : ℤ) (x : R) (b : σ →₀ ℕ),
      (f (L.proj ((d:ℤ)*Finsupp.degree b + ((d:ℤ)*n-q)) x)).coeff b =
      (g (L.proj ((d:ℤ)*Finsupp.degree b + ((d:ℤ)*n-q)) x)).coeff b) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨T,hT⟩ := L.decompose x
  rw [← hT,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply MvPolynomial.ext
  intro b
  have he := h ((d:ℤ)*Finsupp.degree b + (d:ℤ)*n-i) x b
  rwa [show (d:ℤ)*Finsupp.degree b + ((d:ℤ)*n-((d:ℤ)*Finsupp.degree b+(d:ℤ)*n-i)) = i
    by omega] at he

variable [IsAlgClosed K] [CharP K 2] [CharP R 2] [Module.Finite (MvPolynomial σ K) R]
    {w : Omega U n j}

include hr in
theorem simultaneous (hw : Generates w)
    (ho : Order (squared (operator (dual_perfect hr M L hs hw))) n)
    (J : poly K (Fin n) R)
    (hJ : J.val = symbol (squared (operator (dual_perfect hr M L hs hw))) n)
    (hB : Function.Bijective (fun a : R => a • J)) :
    letI := hw.sectionModule L
    ∃! θ : sections U n ≃ₗ[R] canonical K (Fin n) R,
      ∀ v : Omega U n j, ∀ hv : Generates v, ∃ P : poly K (Fin n) R,
        P.val = symbol (squared (operator (dual_perfect hr M L hs hv))) n ∧
        ∀ a : R, θ (hv.sectionsEquiv L a) P = a := by
  let := hw.sectionModule L
  let hf := dual_perfect hr M L hs hw
  obtain ⟨F,_,_,hF'⟩ := whole hr M L hs hw
  obtain ⟨Φ,hΦ,_⟩ := normalized_volume hf ho J hJ hB
  let θ := F.trans Φ
  have he (v : Omega U n j) (hv : Generates v) (a : R) :
      F (hv.sectionsEquiv L a) = (dual_perfect hr M L hs hv).equiv a := by
    obtain ⟨E,_,hE,hE'⟩ := whole hr M L hs hv
    let z := hv.sectionsEquiv L a
    have hx : (F z).lin = (E z).lin := by
      apply projected_ext L (d := d) (n := n)
      intro q x b
      exact (hF' z q x b).symm.trans (hE' z q x b)
    refine Coind.ext fun x => ?_
    exact (DFunLike.congr_fun hx x).trans (hE a x)
  have hθ (a : R) : θ (hw.sectionsEquiv L a) J = a := by
    obtain ⟨P,hP,h⟩ := hΦ _ hf
    have hp : P = J := Subtype.ext (hP.trans hJ.symm)
    subst P
    change Φ (F (hw.sectionsEquiv L a)) J = a
    rw [he]
    exact h a
  refine ⟨θ,?_,?_⟩
  · intro v hv
    obtain ⟨P,hP,h⟩ := hΦ _ (dual_perfect hr M L hs hv)
    refine ⟨P,hP,fun a => ?_⟩
    change Φ (F (hv.sectionsEquiv L a)) P = a
    rw [he]
    exact h a
  intro Ψ hΨ
  obtain ⟨P,hP,h⟩ := hΨ w hw
  have hp : P = J := Subtype.ext (hP.trans hJ.symm)
  subst P
  apply LinearEquiv.ext
  intro z
  obtain ⟨a,rfl⟩ := (hw.sectionsEquiv L).surjective z
  exact form_ext hB ((h a).trans (hθ a).symm)

#print axioms CanonicalOrbit.simultaneous

end CanonicalOrbit
