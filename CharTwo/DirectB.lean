import CharTwo.DirectA
import CharTwo.BarGradedTheoremB

/-!
# Weights and degrees with both sums formed externally

For the height filtration we take the direct sum of the literal successive
quotients. The target is the direct sum of the actual induced modules
with their product of sections. On self-Ext there is a single equivalence
meeting both grading conditions. The canonical module uses the original
algebra and the original action.
-/
namespace CharTwo.Direct
noncomputable section
open AffineGroup Symbol Frontier.Tate
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {G : AffineGroup K A} {J : AffineGroup K B}

variable [IsAlgClosed K] {F : G.Flag} (d : F.Data) (h : G.Reductive)

/-- The dimension and shift use the rank of the integral kernel for the
given group, with no passage to an isogenous group. -/
structure BAt : Prop where
  indices : d.IndexConventions h
  induction : ∀ a : F.P, d.RationalInduction h a (Hull.incl F.minus) (d.lowerCharacter h a)
  ext_dimension : ringKrullDim G.FirstExt = (d.N + d.r : ℕ)
  tate_dimension : ringKrullDim G.T = (d.N + d.r : ℕ)
  ext_twist : d.InverseScalar G.extAction (G.extUntwist h.smooth)
  tate_twist : d.InverseScalar G.tateAction (G.tateUntwist h.smooth)
  ext_upper : d.UpperPresentation (G.extUntwist h.smooth)
  tate_upper : d.UpperPresentation (G.tateUntwist h.smooth)
  tate_height : ∃ e : d.HeightSum (G.tateUntwist h.smooth) ≃ₐ[K] d.SectionSum,
    d.HeightPresentation (G.tateUntwist h.smooth) (G.separating_of_smooth h.smooth) e
  ext_height_and_degree : ∃ e : d.HeightSum (G.extUntwist h.smooth) ≃ₐ[K] d.SectionSum,
    d.HeightPresentation (G.extUntwist h.smooth) (G.separating_of_smooth h.smooth) e ∧
    d.DegreePresentation (G.extUntwist h.smooth) e (fun q => Untwist.sub (G.FirstExtq q))
  ext_good : ∃ J : d.GoodFiltration (G.extUntwist h.smooth), J.Rational (G.separating_of_smooth h.smooth)
  tate_good : ∃ J : d.GoodFiltration (G.tateUntwist h.smooth), J.Rational (G.separating_of_smooth h.smooth)
  exponent : ∀ i : d.Λ, (d.charDegree i : ℤ) = Lattice.pair i.val (∑ b ∈ d.cascade, d.coroot b)
  finite_sections : ∀ i : d.Λ, Module.Finite K (d.nabla i.val)
  finite_degree : ∀ q, Module.Finite K (Untwist.sub (G.FirstExtq q))
  series : Formal.sum (d.extChar h) id Formal.locallyFinite_id =
    Formal.sum (d.nablaChar h) d.charDegree (d.charDegree_finite h)
  canonical : G.extAction_graded.ModuleShift G.extInternal d.D d.D

theorem at_flag : BAt d h := by
  have w := d.weights_and_degrees h
  have c := d.formal_characters h
  obtain ⟨tu,th⟩ := d.directTate h
  obtain ⟨eu,eh⟩ := d.directExt h
  exact ⟨d.index_conventions h,fun i => (d.induction_adjunction h i).2,
    w.ext_dimension,w.tate_dimension,c.ext,c.tate,eu,tu,th,eh,w.ext.good,w.tate.good,
    c.exponent,w.character.finite_sections,w.character.finite_degree,c.ext_formula,d.derived_module_shift h⟩

/-- Choose only a maximal torus and a positive Borel. Such input pairs
exist, and for each the opposite is unique as a subgroup scheme. -/
structure BOver (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] : Prop where
  at_group : ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (h : G.Reductive),
    Nonempty G.Flag ∧ ∀ H : G.Flag, Nonempty H.Data ∧ ∀ d : H.Data, BAt d h
  at_pair : ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (h : G.SchemeCriterion),
    (∃ r, Nonempty (G.SchemePairs r)) ∧
    ∀ {r : ℕ} (f : G.SplitMap r) (hf : f.ClosedImmersion) (hm : f.Maximal)
      (U : G.SubgroupEquations) (hu : U.SchemeBorel), f.InSubgroup U →
      ∃! V : G.SubgroupEquations, ∃ (hv : V.SchemeBorel) (e : f.Opposite U V),
        let H := SplitMap.flag hf hm hu hv (e K)
        U.ideal ⊔ V.ideal = RingHom.ker f.pull.toRingHom ∧ Nonempty H.Data ∧
          ∀ d : H.Data, d.InputTests (G.reductive_iff_scheme.mpr h) f ∧
            BAt d (G.reductive_iff_scheme.mpr h)

theorem theoremB (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] : BOver K where
  at_group := by
    intro A _ _ _ G h
    obtain ⟨hex,hd⟩ := root_data_existence K G h
    exact ⟨hex,fun H => ⟨hd H,fun d => at_flag d h⟩⟩
  at_pair := by
    intro A _ _ _ G h
    obtain ⟨pairs,hp⟩ := theoremBOnSchemePairs K G h
    refine ⟨pairs,?_⟩
    intro r f hf hm U hu ht
    obtain ⟨V,⟨hv,e,hs,hd,hb⟩,hv'⟩ := hp f hf hm U hu ht
    have g := G.reductive_iff_scheme.mpr h
    refine ⟨V,⟨hv,e,hs,hd,fun d => ⟨(hb d).2.1,at_flag d g⟩⟩,?_⟩
    rintro W ⟨hw,ew,he,hdw,hw'⟩
    exact hv' W ⟨hw,ew,he,hdw,fun d => ⟨(hw' d).2.indices,(hw' d).1,d.weights_and_degrees g⟩⟩

end
end CharTwo.Direct
