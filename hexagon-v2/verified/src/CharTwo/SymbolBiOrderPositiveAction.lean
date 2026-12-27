import CharTwo.SymbolBiOrderPositiveTotal
import CharTwo.BarGradedHeightAction

/-! # Rationality of the positive comparison and polynomial coefficient action -/

noncomputable section
namespace CharTwo.Increasing
open AffineGroup
set_option autoImplicit false
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}

theorem induced_on (J : Increasing K B) (X : G.AlgebraAction B) (f : J.Gr ≃ₐ[K] C)
    (hd : G.separating) (hs : ∀ m, Symbol.Weights.Stable X.rep.onPoints (J.space m)) :
    ∃ (Y : G.AlgebraAction J.Gr) (Z : G.AlgebraAction C),
      J.Induced X Y ∧ Y.Equivariant Z f.toAlgHom ∧
      Representation.TestMap Y.rep Z.rep f.toLinearMap ∧
      Representation.TestMap Z.rep Y.rep f.symm.toLinearMap := by
  have hs' (m : ℤ) (x : B) (hx : x ∈ J.space m) (u : G.Dual) : X.rep.action u x ∈ J.space m :=
    Representation.stable_of_points hd X.rep _ (hs m) hx u
  obtain ⟨Z,hZ⟩ := J.induced_equiv (C := C) X f hd hs'
  let Y := Z.alongEquiv (B := J.Gr) f
  have he : Y.Equivariant Z f.toAlgHom := Z.alongEquiv_equivariant (B := J.Gr) f
  refine ⟨Y,Z,?_,he,he.testBoth⟩
  intro m x u
  exact ⟨hs' m x.val x.property u,f.injective <|
    (Z.alongEquiv_action (B := J.Gr) f u (J.term m x)).trans (hZ m x u)⟩

end CharTwo.Increasing

namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)

/-- The polynomial variable is fixed and the displayed group action on
each section is ordinary left translation. -/
def PolynomialTranslates (Z : G.AlgebraAction (Polynomial d.Cartan)) : Prop :=
  ∀ (g : G.Point K) (p : Polynomial d.Cartan) (n : ℕ) (i : d.Λ) (y : G.Point K),
    ((Z.act g p).coeff n).val.coeff i y = (p.coeff n).val.coeff i (g⁻¹*y)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem polynomialTranslates_unique {Z T : G.AlgebraAction (Polynomial d.Cartan)}
    (hz : d.PolynomialTranslates Z) (ht : d.PolynomialTranslates T) (hd : G.separating) :
    Z.ρ = T.ρ := by
  apply AlgebraAction.ext_points hd
  intro g
  apply AlgHom.ext
  intro p
  exact AddMonoidAlgebra.ext (Finsupp.ext fun n => Subtype.ext <|
    AddMonoidAlgebra.ext <| Finsupp.ext fun i => funext fun y =>
      (hz g p n i y).trans (ht g p n i y).symm)

namespace HeightIso
variable {d} (e : d.HeightIso (G.tateUntwist h.smooth))

theorem columnSymbol_act {m j : ℤ} (g : G.Point K) (x y : d.positiveColumn h m j)
    (he : y.val = (G.tateUntwist h.smooth).act g x.val) (i : d.Λ) (z : G.Point K) :
    (e.columnSymbol h m j y).val.coeff i z =
      (e.columnSymbol h m j x).val.coeff i (g⁻¹*z) := by
  rw [e.columnSymbol_apply,e.columnSymbol_apply]
  split
  · have hy : (⟨y.val,y.property.2⟩ : d.tateLevel h ((m-j)/2)) =
        ⟨_,d.W_act _ x.property.2 g⟩ := Subtype.ext he
    change (e.equiv ((d.tateChain h).term _ ⟨y.val,y.property.2⟩)).val.coeff i z = _
    erw [hy]
    exact e.action _ x.val x.property.2 g i z
  rfl

theorem positiveSymbol_act {m : ℤ} (g : G.Point K) (x y : (d.positiveFamily h).space m)
    (he : y.val = (G.familyUntwist h.smooth).act g x.val)
    (n : ℕ) (i : d.Λ) (z : G.Point K) :
    ((e.positiveSymbol h m y).coeff n).val.coeff i z =
      ((e.positiveSymbol h m x).coeff n).val.coeff i (g⁻¹*z) := by
  rw [e.positiveSymbol_coeff,e.positiveSymbol_coeff]
  exact e.columnSymbol_act h g (d.columnRead h m _ x) (d.columnRead h m _ y)
    (by rw [d.columnRead_val,d.columnRead_val,he,G.familyUntwist_coeff]) i z

theorem poly_equivariance {Y : G.AlgebraAction (d.positiveFamily h).Gr}
    {Z : G.AlgebraAction (Polynomial d.Cartan)}
    (hy : (d.positiveFamily h).Induced (G.familyUntwist h.smooth) Y)
    (hz : Y.Equivariant Z (e.positiveEquivOf h).toAlgHom) :
    d.PolynomialTranslates Z := by
  intro g p n i y
  obtain ⟨z,rfl⟩ := (e.positiveEquivOf h).surjective p
  let eval := (d.sectionValue i y).comp ((Polynomial.lcoeff d.Cartan n).restrictScalars K)
  let eval' := (d.sectionValue i (g⁻¹*y)).comp ((Polynomial.lcoeff d.Cartan n).restrictScalars K)
  change eval (Z.act g (e.positiveEquivOf h z)) = eval' (e.positiveEquivOf h z)
  induction z using (d.positiveFamily h).induction with
  | zero => simp
  | add x z hx hz' => simp only [map_add,hx,hz']
  | hom m x =>
    obtain ⟨hs,hx⟩ := hy m x (G.pointDual g)
    have he : Z.act g (e.positiveEquivOf h ((d.positiveFamily h).term m x)) =
        e.positiveEquivOf h ((d.positiveFamily h).term m ⟨_,hs⟩) :=
      (hz.on_act g _).trans (congrArg (e.positiveEquivOf h) ((Y.act_apply g _).trans hx))
    rw [he]
    have hef (v : (d.positiveFamily h).space m) :
        e.positiveEquivOf h ((d.positiveFamily h).term m v) = e.positiveSymbol h m v :=
      e.positiveMap_term h m v
    rw [hef,hef]
    exact e.positiveSymbol_act h g x ⟨_,hs⟩ ((G.familyUntwist h.smooth).act_apply g x.val).symm n i y

theorem positive_rational :
    ∃ (Y : G.AlgebraAction (d.positiveFamily h).Gr) (Z : G.AlgebraAction (Polynomial d.Cartan)),
      (d.positiveFamily h).Induced (G.familyUntwist h.smooth) Y ∧
      d.PolynomialTranslates Z ∧ Y.Equivariant Z (e.positiveEquivOf h).toAlgHom ∧
      Representation.TestMap Y.rep Z.rep (e.positiveEquivOf h).toLinearMap ∧
      Representation.TestMap Z.rep Y.rep (e.positiveEquivOf h).symm.toLinearMap := by
  obtain ⟨Y,Z,hy,hz,ht⟩ := (d.positiveFamily h).induced_on (C := Polynomial d.Cartan)
    (G.familyUntwist h.smooth) (e.positiveEquivOf h) (G.separating_of_smooth h.smooth)
    (d.positiveFamily_stable h)
  exact ⟨Y,Z,hy,e.poly_equivariance h hy hz,hz,ht⟩

end HeightIso
end CharTwo.AffineGroup.Flag.Data
