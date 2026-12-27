import QuotAtlasSeparated

/-! The affine charts induce charts of the concrete given sheaf with
the same point maps. The closed diagonal therefore transfers as well. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas
noncomputable section
set_option autoImplicit false

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L M : Y → Subalgebra K E} {T : ι → Subalgebra K E}

theorem same_chart_maps [∀ y, IsLocalRing (L y)] [∀ y, IsLocalRing (M y)] (he : L = M)
    {c : ∀ i, Affine L (T i)} {d : ∀ i, Affine M (T i)}
    (h : ∀ i, (c i).pt = (d i).pt) (hc : ClosedDiagonal c) : ClosedDiagonal d := by
  subst M
  have e : c = d := by
    funext i
    have eq := h i
    revert eq
    cases c i
    cases d i
    intro eq
    congr
  subst d
  exact hc

variable [PreirreducibleSpace Y] [∀ i, IsFractionRing (T i) E]
    (c : ∀ i, Affine L (T i)) (cover : ∀ y, ∃ i, y ∈ (c i).domain)

theorem concrete_chart (i : ι) : ((GivenSheaf.of_charts c cover).charts i).pt = (c i).pt := by
  let a := GivenSheaf.of_charts c cover
  let g := (a.patch i).homeo (a.onto i)
  let e : PrimeSpectrum (T i) ≃ₜ (a.dom i) := (c i).emb.isEmbedding.toHomeomorph
  funext p
  have he : g (e p) = p := e.symm_apply_apply p
  have hh : g.symm p = e p := g.injective ((g.apply_symm_apply p).trans he.symm)
  exact congrArg Subtype.val hh

theorem concrete_closed [∀ y, IsLocalRing (L y)] (rep : Representatives L)
    (h : ClosedDiagonal c) :
    let a := GivenSheaf.of_charts c cover
    letI := local_of_cover a.charts a.cover
    ClosedDiagonal a.charts := by
  intro a
  let := local_of_cover a.charts a.cover
  exact same_chart_maps (GivenSheaf.recover rep).symm
    (fun i => (concrete_chart c cover i).symm) h

#print axioms concrete_chart
#print axioms concrete_closed

end
end QuotAtlas
