import PhaseTwo.ManuscriptSpringerOpen

/-!
# Units and coordinate divisors in a polynomial chart
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open MvPolynomial

theorem unit_constant {u : MvPolynomial ι K} (h : IsUnit u) :
    ∃ c : K, u = algebraMap K _ c := by
  let R := MvPolynomial ι K
  let f : R →ₐ[K] Polynomial R :=
    aeval fun i => Polynomial.C (X i : R) * Polynomial.X
  let v (t : R) : R →ₐ[K] R := ((Polynomial.aeval t).restrictScalars K).comp f
  have h₁ : v 1 = AlgHom.id K R := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [v,f]
    rfl
  have h₀ : v 0 = (Algebra.ofId K R).comp (MvPolynomial.aeval (fun _ : ι => (0 : K))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [v,f]
  have he : v 1 u = v 0 u := by
    obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp (h.map f)
    change Polynomial.aeval (1 : R) (f u) = Polynomial.aeval (0 : R) (f u)
    rw [← hc,Polynomial.aeval_C,Polynomial.aeval_C]
  rw [h₁,h₀] at he
  exact ⟨_,he⟩

theorem variable_irreducible (i : ι) : Irreducible (X i : MvPolynomial ι K) := by
  let e := (Equiv.optionSubtypeNe i).symm
  let φ := (MvPolynomial.renameEquiv K e).trans (MvPolynomial.optionEquivLeft K _)
  have hX : φ (X i) = Polynomial.X := by
    simp only [φ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    have hei : e i = none := e.eq_symm_apply.mp rfl
    rw [hei, MvPolynomial.optionEquivLeft_X_none]
  have h : Irreducible (φ (X i)) := hX ▸ Polynomial.prime_X.irreducible
  refine ⟨fun hu => h.1 (hu.map φ),fun x y hxy => ?_⟩
  have he := h.2 (show φ (X i) = φ x * φ y by rw [hxy,map_mul])
  exact he.imp (fun h => by simpa using h.map φ.symm) (fun h => by simpa using h.map φ.symm)

end
end PhaseTwo.ManuscriptSpringer
