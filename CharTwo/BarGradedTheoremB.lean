import CharTwo.BarGradedPresentation
import CharTwo.ManuscriptB

/-!
# Theorem B in the external direct sum convention

Both height comparisons use the actual untwisted algebra. The comparison
for Ext realizes the height and cohomological labels on the same map.
-/

noncomputable section

namespace CharTwo.AffineGroup.Flag.Data

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (d : F.Data) (h : G.Reductive)

theorem presentHeight {B : Type} [CommRing B] [Algebra K B]
    {X : G.AlgebraAction B} (e : d.HeightIso X) :
    d.HeightPresentation X (G.separating_of_smooth h.smooth) e.direct := by
  let := d.cartan_domain h
  have hf : Module.Finite K (d.nabla 0) := (d.ext_character h).finite_sections 0
  exact e.presentation _ (d.index_geometry h).2 hf

theorem directTate :
    d.UpperPresentation (G.tateUntwist h.smooth) ∧
    ∃ e : d.HeightSum (G.tateUntwist h.smooth) ≃ₐ[K] d.SectionSum,
      d.HeightPresentation (G.tateUntwist h.smooth) (G.separating_of_smooth h.smooth) e := by
  have hm := (d.weights_and_degrees h).tate
  obtain ⟨e,_⟩ := hm.height
  exact ⟨d.upperPresentation_of_scheme _ hm.upper, e.direct, d.presentHeight h e⟩

theorem directExt :
    d.UpperPresentation (G.extUntwist h.smooth) ∧
    ∃ e : d.HeightSum (G.extUntwist h.smooth) ≃ₐ[K] d.SectionSum,
      d.HeightPresentation (G.extUntwist h.smooth) (G.separating_of_smooth h.smooth) e ∧
      d.DegreePresentation (G.extUntwist h.smooth) e (fun q => Untwist.sub (G.FirstExtq q)) := by
  have hm := d.weights_and_degrees h
  obtain ⟨e,_,_,_,_,_,_,he⟩ := hm.cohomological
  exact ⟨d.upperPresentation_of_scheme _ hm.ext.upper, e.direct, d.presentHeight h e,
    e.degrees _ he⟩

theorem directCup :
    d.UpperPresentation (G.cupUntwist h.smooth) ∧
    ∃ e : d.HeightSum (G.cupUntwist h.smooth) ≃ₐ[K] d.SectionSum,
      d.HeightPresentation (G.cupUntwist h.smooth) (G.separating_of_smooth h.smooth) e ∧
      d.DegreePresentation (G.cupUntwist h.smooth) e (fun q => Untwist.sub (G.Hq q)) := by
  obtain ⟨e,he⟩ := (CharTwo.theoremB K G h F d).cohomological
  exact ⟨d.upperPresentation_of_scheme _ (d.schemeWeights h).2.upper, e.direct,
    d.presentHeight h e, e.degrees _ he⟩

end CharTwo.AffineGroup.Flag.Data
