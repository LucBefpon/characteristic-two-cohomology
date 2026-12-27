import QuotAtlasTarget

/-! The only comparison of the target action with the homogeneous space
is on closed points of product charts, in the release right-action
convention. It involves neither coordinates on O nor section operators. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (translate_base)
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K R A E Y ι : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {X : G.AlgebraAction R}
    [TopologicalSpace Y] {O : Opens Y} {U : Set R} {P : GivenSheaf K E Y}
    {w : O ≃ₜ zariski U} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (a : P.Cover T)

def OnClosed (X : G.AlgebraAction R) (a : P.Cover T) (w : O ≃ₜ zariski U)
    (i : ι) (f : PrimeSpectrum (T i ⊗[K] A) → Y) : Prop :=
  ∀ p : PrimeSpectrum (T i), p.asIdeal.IsMaximal →
    ∀ (h : (a.charts i).pt p ∈ O) (g : G.Point K), ∃ h' : f (Product.over p g) ∈ O,
      primeAt w ⟨_,h'⟩ = comap (X.act g).toRingHom (primeAt w ⟨_,h⟩)

section
variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    (o : P.Patch R O) (α : Action X P.stalks)

theorem target_pull (hs : α.Invariant ⊤ (O : Set Y)) (g : G.Point K) (r : R) :
    a.pullTo α g (U := O) (V := O) (fun _ h => hs g (Subgroup.mem_top _) h)
      (o.coord r) = o.coord (X.act g r) := by
  apply (a.equiv O).injective
  rw [a.pullTo_apply,a.coords,a.coords]
  exact sec_ext fun _ => translate_base (X := X) (E := E) g r

variable [PreirreducibleSpace Y] [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K]
    [IsDomain (E ⊗[K] A)] [∀ i, Algebra.FiniteType K (T i)]

set_option maxHeartbeats 660000 in
theorem product_agreement (red : G.Reductive) (ho : (O : Set Y).Nonempty)
    (he : o.pt = primeAt w) (i : ι) [IsDomain (T i ⊗[K] A)]
    {f : PrimeSpectrum (T i ⊗[K] A) → Y}
    (hp : P.HasPullback (Product.source (T i) A) f) (hc : OnClosed X a w i f) :
    ∃ m : RingedMap P.stalks (Product.source (T i) A), m.pt = f ∧
      m.Agrees o.identification (Product.intoField (T i) A) (Product.rational X E) := by
  let := local_of_cover a.charts a.cover
  obtain ⟨hf,pull,nat,loc⟩ := hp
  let m := a.morphism (M := Product.source (T i) A) (f := f) hf pull nat loc
  refine ⟨m,rfl,Product.agreement_of_closed_points o.identification ho (a.charts i) m red ?_⟩
  intro p hm h g
  obtain ⟨h',eq⟩ := hc p hm h g
  refine ⟨h',?_⟩
  change o.pt ⟨f (Product.over p g),h'⟩ = comap (X.act g).toRingHom (o.pt ⟨_,h⟩)
  rw [he]
  exact eq

end

#print axioms product_agreement
#print axioms target_pull

end
end QuotAtlas
