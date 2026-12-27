import CharTwo.BarGradedTheoremB
import CharTwo.BarGradedUntwist
import CharTwo.BarGradedHeightMap

/-!
# Passing from order to height

The untwisted order symbol gives an isomorphism on the *external*
height sums. In the iterated filtration the original order becomes
the cohomological label of the corresponding costandard module.
-/

noncomputable section

namespace CharTwo.AffineGroup.Flag.Data

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (d : F.Data) (h : G.Reductive)

def iteratedSymbol :
    d.HeightSum h.orderUntwist ≃ₐ[K] d.HeightSum (G.extUntwist h.smooth) :=
  h.untwistOrderSymbol.directHeights d

theorem iteratedSymbol_term (m : ℤ) (x : Untwist K G.OrderSum)
    (hx : x ∈ d.W h.orderUntwist.rep m) :
    d.iteratedSymbol h (d.heightTerm h.orderUntwist m x hx) =
      d.heightTerm (G.extUntwist h.smooth) m (Untwist.equiv h.orderSumSymbol x)
        ((h.untwistOrderSymbol.level d m x).mpr hx) :=
  h.untwistOrderSymbol.directHeights_term d m x hx

theorem iteratedSymbol_height (m : ℤ) (z : d.HeightSum h.orderUntwist) :
    d.iteratedSymbol h z ∈ (d.heightFiltration (G.extUntwist h.smooth)).stepSummand m ↔
      z ∈ (d.heightFiltration h.orderUntwist).stepSummand m :=
  h.untwistOrderSymbol.directHeights_grade d m z

theorem iteratedSymbol_degree (q : ℕ) (z : d.HeightSum h.orderUntwist) :
    d.iteratedSymbol h z ∈ (d.heightFiltration (G.extUntwist h.smooth)).stepPart
        (Untwist.sub (G.FirstExtq q)) ↔
      z ∈ (d.heightFiltration h.orderUntwist).stepPart (Untwist.sub (G.orderSummand q)) :=
  h.untwistOrderSymbol.directHeights_piece d (h.untwistOrderSymbol_degree q) z

theorem iteratedSymbol_equivariant {U : G.AlgebraAction (d.HeightSum h.orderUntwist)}
    {V : G.AlgebraAction (d.HeightSum (G.extUntwist h.smooth))}
    (hu : (d.heightFiltration h.orderUntwist).StepInduced h.orderUntwist U)
    (hv : (d.heightFiltration (G.extUntwist h.smooth)).StepInduced (G.extUntwist h.smooth) V) :
    RationalIso U V (d.iteratedSymbol h) :=
  h.untwistOrderSymbol.directHeights_equivariant d hu hv

theorem directIterated :
    ∃ e : d.HeightSum (G.extUntwist h.smooth) ≃ₐ[K] d.SectionSum,
      d.HeightPresentation (G.extUntwist h.smooth) (G.separating_of_smooth h.smooth) e ∧
      d.DegreePresentation (G.extUntwist h.smooth) e (fun q => Untwist.sub (G.FirstExtq q)) ∧
      d.HeightPresentation h.orderUntwist (G.separating_of_smooth h.smooth)
        ((d.iteratedSymbol h).trans e) ∧
      d.DegreePresentation h.orderUntwist ((d.iteratedSymbol h).trans e)
        (fun q => Untwist.sub (G.orderSummand q)) := by
  obtain ⟨e,_,_,_,_,_,_,he⟩ := d.ext_graded h
  let f := h.untwistOrderSymbol.heightIso d e
  have eq : f.direct = (d.iteratedSymbol h).trans e.direct :=
    AlgEquiv.ext (h.untwistOrderSymbol.directHeights_comp d e)
  refine ⟨e.direct,d.presentHeight h e,e.degrees _ he,?_⟩
  rw [← eq]
  refine ⟨d.presentHeight h f,f.degrees _ ?_⟩
  intro q z
  exact (he q _).trans (h.untwistOrderSymbol.heights_piece d
    (h.untwistOrderSymbol_degree q) z)

end CharTwo.AffineGroup.Flag.Data
