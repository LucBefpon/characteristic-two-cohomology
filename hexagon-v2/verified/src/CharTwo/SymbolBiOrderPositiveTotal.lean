import CharTwo.SymbolBiOrderPositiveMap

/-! # The full algebra comparison with the positively graded polynomial Cartan algebra -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)

namespace HeightIso
variable {d} (e : d.HeightIso (G.tateUntwist h.smooth))

theorem lift_cartan (i : d.Λ) (y : d.cartanFamily.space i) (j : ℤ)
    (hj : -j ≤ d.degree i.val) :
    ∃ x : d.positiveColumn h (j + 2*d.height i.val) j,
      e.columnSymbol h _ _ x = d.cartanFamily.incl i y := by
  have hs : d.sectionEntry i y ∈ d.sectionSupport
      ((d.orderLabels h).aboveRow (d.height i.val) (-j)) :=
    d.support_entry ((d.orderLabels h).mem_aboveRow.mpr ⟨rfl,hj⟩) y
  rw [← d.orderPiece_support h _ _ e] at hs
  obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hs
  have he' := congrArg d.sectionEquiv he
  change d.sectionEquiv (e.direct (d.heightTerm (G.tateUntwist h.smooth) _
    z.val z.property)) = _ at he'
  have he'' := (e.direct_term (d.height i.val) z.val z.property).symm.trans
    (he'.trans (d.sectionEquiv_section i y))
  have hm : (j + 2*d.height i.val - j)/2 = d.height i.val := by omega
  let x : d.positiveColumn h (j + 2*d.height i.val) j :=
    ⟨z.val,hz,by rw [hm]; exact z.property⟩
  exact ⟨x,(e.columnSymbol_top h x (r := d.height i.val) rfl z.property).trans he''⟩

theorem lift_polynomial (i : d.Λ) (y : d.cartanFamily.space i) (n : ℕ) :
    ∃ z ∈ (d.positiveFamily h).grade (n + (2*d.height i.val - d.degree i.val)),
      e.positiveMap h z = Polynomial.monomial n (d.cartanFamily.incl i y) := by
  obtain ⟨x,hx⟩ := e.lift_cartan h i y (n - d.degree i.val) (by omega)
  refine ⟨(d.positiveFamily h).term _ (d.columnEntry h _ _ x),?_,?_⟩
  · rw [show (n : ℤ) + (2*d.height i.val - d.degree i.val) =
      n - d.degree i.val + 2*d.height i.val by omega]
    exact ⟨_,rfl⟩
  rw [e.positiveMap_term,e.positiveSymbol_entry,hx,d.cartanShift_incl,sub_add_cancel,
    Int.toNat_natCast]

theorem positiveMap_surjective : Function.Surjective (e.positiveMap h) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x,rfl⟩ := hp
    obtain ⟨y,rfl⟩ := hq
    exact ⟨x+y,map_add _ _ _⟩
  | monomial n y =>
    induction y using d.cartanFamily.induction with
    | zero => exact ⟨0,(map_zero _).trans (map_zero _).symm⟩
    | add y z hy hz =>
      obtain ⟨u,hu⟩ := hy
      obtain ⟨v,hv⟩ := hz
      exact ⟨u+v,by rw [map_add,hu,hv,map_add]⟩
    | hom i y =>
      obtain ⟨z,_,hz⟩ := e.lift_polynomial h i y n
      exact ⟨z,hz⟩

/-- Any choice of height comparison on Tate yields the full comparison. -/
def positiveEquivOf : (d.positiveFamily h).Gr ≃ₐ[K] Polynomial d.Cartan :=
  AlgEquiv.ofBijective _ ⟨e.positiveMap_injective h,e.positiveMap_surjective h⟩

end HeightIso

def positiveEquiv : (d.positiveFamily h).Gr ≃ₐ[K] Polynomial d.Cartan :=
  (d.tateRows h).positiveEquivOf h

theorem positiveEquiv_grade (m : ℤ) (z : (d.positiveFamily h).Gr) :
    (∀ n : ℕ, (d.positiveEquiv h z).coeff n ∈
      d.cartanPiece (fun a => 2*d.height a - d.degree a) (m-n)) ↔
      z ∈ (d.positiveFamily h).grade m :=
  (d.tateRows h).positiveMap_grade h m z

theorem positiveEquiv_term (m : ℤ) (x : (d.positiveFamily h).space m) :
    d.positiveEquiv h ((d.positiveFamily h).term m x) =
      (d.tateRows h).positiveSymbol h m x :=
  (d.tateRows h).positiveMap_term h m x

end CharTwo.AffineGroup.Flag.Data
