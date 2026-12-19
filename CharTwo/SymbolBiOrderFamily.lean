import CharTwo.SymbolBiOrderBasis
import CharTwo.SymbolBiOrderFamilyGood

/-! # Weight support and rational good filtration of the extended family -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data.UpperIso
open AddMonoidAlgebra
set_option autoImplicit false
attribute [local instance] Flag.familyPolynomial Flag.familyTower
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [IsAlgClosed K] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  (h : G.Reductive) (u : d.UpperIso (G.tateUntwist h.smooth))

theorem family_weight_iff (a : F.P) (x : F.familyUpper h.smooth) :
    x.val ∈ d.weight (G.familyUntwist h.smooth).rep a ↔
      ∀ j : ℤ, (F.readUpper h.smooth j x).val ∈ d.weight (G.tateUntwist h.smooth).rep a := by
  have act (j : ℤ) (t : G.Point K) :
      G.uReesCoeff j ((G.familyUntwist h.smooth).rep.onPoints t x.val) =
        (G.tateUntwist h.smooth).rep.onPoints t (F.readUpper h.smooth j x).val := by
    rw [AlgebraAction.act_rep,AlgebraAction.act_rep,G.familyUntwist_coeff]
    rfl
  constructor
  · intro hx j t ht
    rw [← act,(d.weights.mem_eig _).mp hx t ht,map_smul]
    rfl
  · intro hx t ht
    apply G.uRees_ext
    intro j
    rw [act,(d.weights.mem_eig _).mp (hx j) t ht,map_smul]
    rfl

theorem reesBasis_weight (a : F.P) (x : F.familyUpper h.smooth) :
    x.val ∈ d.weight (G.familyUntwist h.smooth).rep a ↔
      ∀ i : d.Λ, i.val ≠ a → (u.reesBasis h).repr x i = 0 := by
  rw [family_weight_iff h]
  constructor
  · intro hx i hi
    refine AddMonoidAlgebra.ext (Finsupp.ext (fun n => ?_))
    rw [u.reesBasis_coeff, (u.weight a _).mp (hx _) i hi]
    rfl
  · intro hx j
    apply (u.weight a _).mpr
    intro i hi
    by_contra hz
    have hj := (u.upper_order_iff h (F.readUpper h.smooth j x) (-j)).mp
      ((G.mem_uOrderAt (q := -j)).mp (G.uReesCoeff_mem j x.val)) i hz
    have he := u.reesBasis_coeff h x i (j+d.degree i.val).toNat
    rw [hx i hi,show ((j+d.degree i.val).toNat : ℤ) - d.degree i.val = j by omega] at he
    exact hz he.symm

def schemeFamilyEquiv :
    AddMonoidAlgebra (Polynomial K) d.Λ ≃ₐ[K] d.upperInvariants (G.familyUntwist h.smooth) :=
  (u.reesUpperEquivK h).trans (Subalgebra.equivOfEq _ _ (d.upperFixed_eq h _))

theorem schemeFamily_weight (a : F.P) (x : d.upperInvariants (G.familyUntwist h.smooth)) :
    x.val ∈ d.weight (G.familyUntwist h.smooth).rep a ↔
      ∀ i : d.Λ, i.val ≠ a → ((u.schemeFamilyEquiv h).symm x).coeff i = 0 :=
  u.reesBasis_weight h a ((Subalgebra.equivOfEq _ _ (d.upperFixed_eq h _)).symm x)

end CharTwo.AffineGroup.Flag.Data.UpperIso

namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
attribute [local instance] Flag.familyPolynomial
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [IsAlgClosed K] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
  (h : G.Reductive)

/-- The actual fixed algebra for the upper subgroup scheme, with an
explicit weight criterion, together with the rational good filtration. -/
theorem family_weights :
    (∃ J : d.GoodFiltration (G.familyUntwist h.smooth),
      J.Rational (G.separating_of_smooth h.smooth)) ∧
    (∃ e : d.upperInvariants (G.familyUntwist h.smooth) ≃ₐ[K]
        AddMonoidAlgebra (Polynomial K) d.Λ,
      ∀ a x, x.val ∈ d.weight (G.familyUntwist h.smooth).rep a ↔
        ∀ i : d.Λ, i.val ≠ a → (e x).coeff i = 0) ∧
    ∃ (u : d.UpperIso (G.tateUntwist h.smooth))
      (b : Module.Basis d.Λ (Polynomial K) ↥(F.familyUpper h.smooth)),
      (∀ i j, b i * b j = b (i + j)) ∧
      ∀ i, (b i).val.val.val = AddMonoidAlgebra.single (-d.degree i.val) (u.monomial i 1).val.val ∧
        ∀ j, (u.monomial i 1).val.val ∈ G.orderAt j ↔ j ≤ d.degree i.val := by
  obtain ⟨u⟩ := (CharTwo.theoremB K G h F d).tate_weights.upper
  exact ⟨d.family_good h,⟨(u.schemeFamilyEquiv h).symm,u.schemeFamily_weight h⟩,
    u,u.reesBasis h,u.reesBasis_mul h,fun i => ⟨u.reesBasis_val h i,u.exact_order h i one_ne_zero⟩⟩

end CharTwo.AffineGroup.Flag.Data
