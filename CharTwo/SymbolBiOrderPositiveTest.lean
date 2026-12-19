import CharTwo.SymbolBiOrderPositiveAction

/-! # The rational action on every polynomial costandard summand -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

def polynomialRead (n : ℕ) (i : d.Λ) : Polynomial d.Cartan →ₗ[K] d.nabla i.val :=
  (d.cartanFamily.component i).comp ((Polynomial.lcoeff d.Cartan n).restrictScalars K)

def polynomialEntry (n : ℕ) (i : d.Λ) : d.nabla i.val →ₗ[K] Polynomial d.Cartan :=
  ((Polynomial.monomial (R := d.Cartan) n).restrictScalars K).comp (d.cartanFamily.incl i)

theorem polynomialRead_val (n : ℕ) (i : d.Λ) (p : Polynomial d.Cartan) :
    (d.polynomialRead n i p).val = (p.coeff n).val.coeff i := rfl

theorem polynomialEntry_val (n : ℕ) (i : d.Λ) (x : d.nabla i.val) :
    d.polynomialEntry n i x = Polynomial.monomial n (d.cartanFamily.incl i x) := rfl

namespace PolynomialTranslates
variable {d} {Z : G.AlgebraAction (Polynomial d.Cartan)} (hz : d.PolynomialTranslates Z)
  (hd : G.separating)

include hz in
theorem read (n : ℕ) (i : d.Λ) :
    Representation.TestMap Z.rep (Induced.rep hd d.weights i.val) (d.polynomialRead n i) := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Representation.intertwines_points hd _ _ _).mpr
  intro g p
  rw [Induced.onPoints,AlgebraAction.act_rep]
  exact Subtype.ext (funext fun y => (hz g p n i y).symm)

include hz in
theorem entry (n : ℕ) (i : d.Λ) :
    Representation.TestMap (Induced.rep hd d.weights i.val) Z.rep (d.polynomialEntry n i) := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Representation.intertwines_points hd _ _ _).mpr
  intro g x
  rw [Induced.onPoints,AlgebraAction.act_rep]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => Subtype.ext
    (AddMonoidAlgebra.ext (Finsupp.ext (fun j => funext fun y => ?_))))
  rw [hz g _ m j y,d.polynomialEntry_val,d.polynomialEntry_val,Polynomial.coeff_monomial,
    Polynomial.coeff_monomial]
  by_cases hm : m = n
  · subst m
    erw [Finsupp.single_eq_same,Finsupp.single_eq_same,d.cartanFamily.incl_val,
      d.cartanFamily.incl_val,AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.coeff_single]
    by_cases hj : j = i
    · subst j
      rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
      rfl
    rw [Finsupp.single_eq_of_ne hj,Finsupp.single_eq_of_ne hj]
    rfl
  rw [Finsupp.single_eq_of_ne hm,Finsupp.single_eq_of_ne hm]
  rfl

include hz in
theorem onTest {S : Type} [CommRing S] [Algebra K S] (n : ℕ) (i : d.Λ)
    (g y : G.Point S) (z : S ⊗[K] Polynomial d.Cartan) :
    Induced.value hd d.weights i.val y
        ((d.polynomialRead n i).baseChange S (Z.rep.onTest S g z)) =
      Induced.value hd d.weights i.val (g⁻¹*y)
        ((d.polynomialRead n i).baseChange S z) := by
  erw [← hz.read hd n i S g z,Induced.onTest]

end PolynomialTranslates

variable [CharP K 2] [Algebra.FiniteType K A] (h : G.Reductive)

theorem positiveEquiv_rational :
    ∃ (Y : G.AlgebraAction (d.positiveFamily h).Gr) (Z : G.AlgebraAction (Polynomial d.Cartan)),
      (d.positiveFamily h).Induced (G.familyUntwist h.smooth) Y ∧
      d.PolynomialTranslates Z ∧ Y.Equivariant Z (d.positiveEquiv h).toAlgHom ∧
      Representation.TestMap Y.rep Z.rep (d.positiveEquiv h).toLinearMap ∧
      Representation.TestMap Z.rep Y.rep (d.positiveEquiv h).symm.toLinearMap ∧
      ∀ (n : ℕ) (i : d.Λ),
        Representation.TestMap Z.rep
          (Induced.rep (G.separating_of_smooth h.smooth) d.weights i.val) (d.polynomialRead n i) ∧
        Representation.TestMap (Induced.rep (G.separating_of_smooth h.smooth) d.weights i.val)
          Z.rep (d.polynomialEntry n i) := by
  obtain ⟨Y,Z,hy,hz,he,hf,hg⟩ := (d.tateRows h).positive_rational h
  exact ⟨Y,Z,hy,hz,he,hf,hg,fun n i => ⟨hz.read _ n i,hz.entry _ n i⟩⟩

end CharTwo.AffineGroup.Flag.Data
