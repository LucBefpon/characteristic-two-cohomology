import CharTwo.VertexDualityParameters

/-!
# The actual polynomial presentation and finite cover

We regard the ambient algebra both as a polynomial extension of the
normalization and as a polynomial ring on the disjoint union of variables.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]
    {σ B : Type} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    {W : IndexedAlgebra K R ℤ}

abbrev PolyRing (K σ ι : Type) [Field K] := MvPolynomial ι (MvPolynomial σ K)

def change (K ι : Type) [Field K] [Algebra K R] (r : σ → R) :
    PolyRing K σ ι →ₐ[K] MvPolynomial ι R := mapAlgHom (aeval r)

def present (K : Type) [Field K] [Algebra K R] (r : σ → R) (x : ι → R) :
    PolyRing K σ ι →ₐ[K] R := ((aeval x).restrictScalars K).comp (change K ι r)

theorem change_coeff (f : PolyRing K σ ι) (a : ι →₀ ℕ) :
    (change K ι r f).coeff a = aeval r (f.coeff a) := by
  rw [change,mapAlgHom_apply,coeff_map]
  rfl

theorem change_C (c : MvPolynomial σ K) :
    change K ι r (C c) = C (aeval r c) := by
  rw [change,mapAlgHom_apply,map_C]
  rfl

theorem change_X (i : ι) : change K ι r (X i) = X i := by
  rw [change,mapAlgHom_apply,map_X]

theorem present_apply (x : ι → R) (f : PolyRing K σ ι) :
    present K r x f = aeval x (change K ι r f) := rfl

theorem present_C (x : ι → R) (c : MvPolynomial σ K) :
    present K r x (C c) = aeval r c := by
  rw [present_apply,change_C,aeval_C]
  rfl

theorem present_X (x : ι → R) (i : ι) : present K r x (X i) = x i := by
  rw [present_apply,change_X,aeval_X]

theorem change_graded (hr : ∀ s, r s ∈ W.space d) {e : ι → ℕ} {j : ℤ} {p : PolyRing K σ ι}
    (hp : p ∈ (polynomials K σ d e).space j) :
    change K ι r p ∈ (weighted W e).space j := by
  intro a
  rw [change_coeff]
  exact parameters_eval W (hp a) hr

theorem present_graded (hr : ∀ s, r s ∈ W.space d) {e : ι → ℕ} {x : ι → R}
    (hx : ∀ i, x i ∈ W.space (e i)) {j : ℤ} {p : PolyRing K σ ι}
    (hp : p ∈ (polynomials K σ d e).space j) :
    present K r x p ∈ W.space j :=
  graded_aeval W e (change_graded hr hp) hx

def flatten (K σ ι : Type) [Field K] : MvPolynomial (ι ⊕ σ) K ≃ₐ[K] PolyRing K σ ι :=
  MvPolynomial.sumAlgEquiv K ι σ

end
end CharTwo.Canonical.Ambient
