import IndBChartRational

/-!
Comparison with the general rational induction functor. The isomorphism
is uniquely characterized by restriction to the actual affine charts.
We apply the existing SectionModel adjunction to the new rational object.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation Cell Cell.Atlas
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A B S : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {F : G.Flag} {D : AffineGroup K B}
  (d : F.Data) (red : G.Reductive) (a : F.P)
  {j : D.Hom G} {χ : D.NaturalCharacter}

/-- The chart sections have the same regular coordinates when pulled
back to G. The source of this map is the finite chart equalizer. -/
def chartModel (X : SectionModel j χ (d.costandard red a)) :
    SectionModel j χ (chartRep d red a) where
  coordinate := HomSpace.comp X.coordinate
    ⟨(chartGround d red a).symm.toLinearMap,chartRep_from d red a⟩
  injective := X.injective.comp (chartGround d red a).symm.injective
  sections z := by
    rw [←X.sections]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(chartGround d red a).symm x,rfl⟩
    rintro ⟨y,rfl⟩
    exact ⟨chartGround d red a y,congrArg X.coordinate.val
      ((chartGround d red a).symm_apply_apply _)⟩

theorem chart_frame (x : ChartSpace d red a K) (f : K →ₐ[K] S) (g : G.Point S) :
    (assemble x).value f g = g.eval (d.sectionCoordinate red a ((chartGround d red a).symm x)) := by
  obtain ⟨y,rfl⟩ := (chartGround d red a).surjective x
  rw [LinearEquiv.symm_apply_apply]
  change (assemble ((charts d red).readCharts (ground d red a y))).value f g = _
  rw [assemble_read,ground_value]

theorem chart_generic (x : ChartSpace d red a K) (f : K →ₐ[K] S)
    (t : (charts d red).tags) (u : d.upperScheme.Point S) :
    eval f u (x.val t) =
      (liftPoint d.upperInclusion t.val u).eval
        (d.sectionCoordinate red a ((chartGround d red a).symm x)) := by
  rw [←(charts d red).assemble_eval,chart_frame]

/-- All actions in these two universal properties are rational coactions.
The tests determining the maps use only evaluation in the chart functions
or in the identity frame of their glued section. -/
def ChartInduction (j : D.Hom G) (χ : D.NaturalCharacter) : Prop :=
  (∃! q : ChartSpace d red a K ≃ₗ[K] (j.sections χ),
    (chartRep d red a).Intertwines (j.inductionRep χ) q.toLinearMap ∧
      ∀ x {S : Type} [CommRing S] [Algebra K S] (f : K →ₐ[K] S)
        (t : (charts d red).tags) (u : d.upperScheme.Point S),
        eval f u (x.val t) = (liftPoint d.upperInclusion t.val u).eval (q x).val) ∧
  ∀ {M : Type} [AddCommGroup M] [Module K M] (V : G.Representation M),
    ∃! e : V.homSpace (chartRep d red a) ≃ₗ[K] (V.pullAlong j).homSpace χ.line,
      (∀ p x, (e p).val x = (assemble (p.val x)).value (AlgHom.id K K) 1) ∧
      ∀ l x {S : Type} [CommRing S] [Algebra K S] (f : K →ₐ[K] S)
        (t : (charts d red).tags) (u : d.upperScheme.Point S),
        eval f u (((e.symm l).val x).val t) =
          Representation.scalar S l.val
            (V.onTest S (liftPoint d.upperInclusion t.val u)⁻¹ (1 ⊗ₜ[K] x))

private theorem from_model (X : SectionModel j χ (d.costandard red a))
    (hX : X.coordinate.val = d.sectionCoordinate red a) : ChartInduction d red a j χ := by
  let Y := chartModel d red a X
  have hc (x : ChartSpace d red a K) :
      Y.coordinate.val x = d.sectionCoordinate red a ((chartGround d red a).symm x) :=
    DFunLike.congr_fun hX _
  constructor
  · obtain ⟨q,⟨hq,he⟩,_⟩ := j.canonical_unique χ Y
    have test (x : ChartSpace d red a K) {S : Type} [CommRing S] [Algebra K S]
        (f : K →ₐ[K] S) (t : (charts d red).tags) (u : d.upperScheme.Point S) :
        eval f u (x.val t) = (liftPoint d.upperInclusion t.val u).eval (q x).val := by
      rw [he,hc,chart_generic]
    refine ⟨q,⟨hq,test⟩,?_⟩
    rintro q' ⟨_,test'⟩
    apply LinearEquiv.ext
    intro x
    obtain ⟨y,hy⟩ := q.surjective (q' x)
    have hyx : y = x := by
      apply Subtype.ext
      funext t
      have h := test y includeLeft t (d.upperScheme.input K)
      rw [eval_generic,hy,←test',eval_generic] at h
      exact h
    exact hy.symm.trans (congrArg q hyx)
  intro M _ _ V
  have he (p : V.homSpace (chartRep d red a)) (x : M) :
      (Y.reciprocity V p).val x = (assemble (p.val x)).value (AlgHom.id K K) 1 := by
    rw [SectionModel.reciprocity_apply,hc,chart_frame]
    rfl
  refine ⟨Y.reciprocity V,⟨he,?_⟩,?_⟩
  · intro l x S _ _ f t u
    rw [chart_generic,←hc]
    exact Y.reciprocity_symm_test V l x _
  intro e h
  exact LinearEquiv.ext fun p => Subtype.ext (LinearMap.ext fun x =>
    (h.1 p x).trans (he p x).symm)

theorem chart_induction :
    ChartInduction d red a (Hull.incl F.minus) (d.lowerCharacter red a) :=
  from_model d red a (d.sectionModel red a) rfl

theorem chart_induction_at {f : G.SplitMap F.rank} (hf : F.T.splitMap = f)
    (hj : j.SchemeBorel) (hp : (j.point (R := K)).range = F.minus)
    (χ : D.NaturalCharacter) (hχ : j.ExtendsCharacter f a χ) :
    ChartInduction d red a j χ :=
  from_model d red a (d.sectionModelAt red a hf hj hp χ hχ) rfl

#print axioms chart_frame
#print axioms chart_generic
#print axioms chart_induction
#print axioms chart_induction_at
end IndB.Borel
