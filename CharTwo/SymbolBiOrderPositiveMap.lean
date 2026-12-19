import CharTwo.SymbolBiOrderPositiveSymbol

/-! # The associated graded map and its complete degree criterion -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)

namespace HeightIso
variable {d} (e : d.HeightIso (G.tateUntwist h.smooth))

theorem positiveSymbol_product (m n : ℤ) (x : (d.positiveFamily h).space m)
    (y : (d.positiveFamily h).space n) :
    e.positiveSymbol h (m+n) ⟨x.val*y.val,(d.positiveFamily h).mul x.property y.property⟩ =
      e.positiveSymbol h m x * e.positiveSymbol h n y :=
  e.positiveSymbol_mul h m n x y

def positiveMap : (d.positiveFamily h).Gr →ₐ[K] Polynomial d.Cartan :=
  (d.positiveFamily h).descend (C := Polynomial d.Cartan) (e.positiveSymbol h)
    (e.positiveSymbol_one h) (e.positiveSymbol_product h)
    (fun m x => (e.positiveSymbol_zero h m x).mpr)

theorem positiveMap_term (m : ℤ) (x : (d.positiveFamily h).space m) :
    e.positiveMap h ((d.positiveFamily h).term m x) = e.positiveSymbol h m x :=
  by erw [positiveMap,Increasing.descend_term]

theorem positiveMap_component (m : ℤ) (z : (d.positiveFamily h).Gr) (n : ℕ) (i : d.Λ) :
    ((e.positiveMap h ((d.positiveFamily h).component m z)).coeff n).val.coeff i =
      if 2*d.height i.val - d.degree i.val = m - n then
        ((e.positiveMap h z).coeff n).val.coeff i else 0 := by
  induction z using (d.positiveFamily h).induction with
  | zero => simp
  | add z w hz hw =>
    simp only [map_add,Subalgebra.coe_add,
      AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hz,hw]
    split <;> simp
  | hom r x =>
    by_cases hr : m = r
    · subst r
      rw [(d.positiveFamily h).component_term,e.positiveMap_term]
      split
      · rfl
      next hs => exact by_contra fun hn => hs (e.positiveSymbol_support h m x n i hn)
    rw [(d.positiveFamily h).component_other hr,map_zero,e.positiveMap_term]
    split
    · next hm =>
      symm
      by_contra hn
      have ht := e.positiveSymbol_support h r x n i hn
      omega
    rfl

theorem positiveMap_injective : Function.Injective (e.positiveMap h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply (d.positiveFamily h).component_ext
  intro m
  rw [map_zero]
  have he : e.positiveMap h ((d.positiveFamily h).component m z) = 0 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n => Subtype.ext
      (AddMonoidAlgebra.ext (Finsupp.ext (fun i => ?_))))
    rw [e.positiveMap_component,hz]
    simp
  obtain ⟨x,hx⟩ := (d.positiveFamily h).component_mem m z
  rw [← hx,e.positiveMap_term,e.positiveSymbol_zero] at he
  rw [← hx,(d.positiveFamily h).term_zero_iff]
  exact he

/-- Membership in either grade detects membership in the other. -/
theorem positiveMap_grade (m : ℤ) (z : (d.positiveFamily h).Gr) :
    (∀ n : ℕ, (e.positiveMap h z).coeff n ∈
      d.cartanPiece (fun a => 2*d.height a - d.degree a) (m-n)) ↔
      z ∈ (d.positiveFamily h).grade m := by
  constructor
  · intro hz
    apply (d.positiveFamily h).mem_grade_iff.mpr
    apply e.positiveMap_injective h
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n => Subtype.ext
      (AddMonoidAlgebra.ext (Finsupp.ext (fun i => ?_))))
    rw [e.positiveMap_component]
    split
    · rfl
    · next hn => exact (hz n i hn).symm
  · rintro ⟨x,rfl⟩ n i hi
    rw [e.positiveMap_term]
    exact by_contra fun hn => hi (e.positiveSymbol_support h m x n i hn)

end HeightIso
end CharTwo.AffineGroup.Flag.Data
