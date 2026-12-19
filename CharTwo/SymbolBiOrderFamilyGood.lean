import CharTwo.SymbolBiOrderLaurent
import CharTwo.SymbolBiOrderInterleave

/-! # The rational good filtration on the extended Tate Rees algebra -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag}

def SectionSeries.asGood [Infinite K] {d : F.Data} {X : G.AlgebraAction B} {P : d.Λ → Prop}
    (J : d.SectionSeries X.rep P) : d.GoodFiltration X where
  stage := J.stage
  zero := J.zero
  mono := J.mono
  exhaustive := J.exhaustive
  stable n g x hx := (X.act_rep g x) ▸ J.stable n g x hx
  factor n := by
    rcases J.factor n with ⟨h,_⟩ | ⟨i,_,_,_,f,hf,hk,ha⟩
    · exact Or.inl h
    refine Or.inr ⟨i.val,i.property.2,f,hf,hk,fun g x => ?_⟩
    exact (congrArg f (Subtype.ext (X.act_rep g x.val).symm)).trans (ha g x)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (d : F.Data) (h : G.Reductive)

/-- The direct sum of the order spaces indexed by the Laurent exponent,
inside the actual inverse scalar twist of the relative algebra. -/
def familyColumns : Columns (G.familyUntwist h.smooth).rep
    (fun j : ℤ => h.orderRep (-j).toNat) where
  read := G.uReesRead
  entry j := G.uReesMon j
  same i x := Subtype.ext (G.uReesCoeff_same i x)
  other _ _ h x := Subtype.ext (G.uReesCoeff_other h x)
  detects x hx := by
    apply G.uRees_ext
    intro i
    rw [map_zero]
    exact congrArg (fun y : G.uOrder (-i).toNat => y.val) (hx i)
  finite x := by
    refine ⟨x.val.val.coeff.support,fun i hi => Subtype.ext ?_⟩
    change G.uReesCoeff i x = 0
    rw [G.uReesCoeff_apply,Finsupp.notMem_support_iff.mp hi,map_zero]
  acts := G.familyUntwist_read h

/-- Formula for the acting group on a single Laurent monomial. -/
theorem family_monomial_test (i : ℤ) :
    Representation.TestMap (h.orderRep (-i).toNat) (G.familyUntwist h.smooth).rep
      (G.uReesMon i) := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Representation.intertwines_points (G.separating_of_smooth h.smooth) _ _ _).mpr
  intro g x
  apply G.uRees_ext
  intro j
  rw [AlgebraAction.act_rep,G.familyUntwist_coeff]
  by_cases hj : j = i
  · subst j
    rw [G.uReesCoeff_same,G.uReesCoeff_same,h.orderRep_val,AlgebraAction.act_rep]
  rw [G.uReesCoeff_other hj,map_zero,G.uReesCoeff_other hj]

theorem family_series :
    Nonempty (d.SectionSeries (G.familyUntwist h.smooth).rep
      (fun a => ∃ j : ℤ, -j ≤ d.degree a.val)) := by
  choose J _ using fun j : ℤ => d.order_good h (-j)
  exact (familyColumns h).interleave (P := fun j a => -j ≤ d.degree a.val) J

/-- Good filtration in exactly the sense used for the two algebras of
Theorem B, now on the full family. -/
theorem family_good :
    ∃ J : d.GoodFiltration (G.familyUntwist h.smooth),
      J.Rational (G.separating_of_smooth h.smooth) := by
  obtain ⟨s⟩ := d.family_series h
  exact ⟨s.asGood,s.asGood.rational _⟩

end CharTwo.AffineGroup.Flag.Data
