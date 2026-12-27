import Char2AtlasPointEquivalence
import Char2AtlasSheafOperator

/-!
An action given on the original section rings supplies the last hypothesis
of GivenSheaf.All. The only comparison with X is on ordinary closed points
of the open, and the algebra-map input is over the actual product chart.
-/
namespace Char2Atlas.GivenSheaf.Cover
open TopologicalSpace CharTwo CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E Q R Y Z ι A : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {O : Opens Y} {P : GivenSheaf K E Y} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (a : P.Cover T)

section Source
variable [Field Q] [Algebra K Q] [TopologicalSpace Z] {M : Z → Subalgebra K Q}

/-- Transport pullback on a given sheaf to its common-field model.
The locality condition asks for an inverse on a neighborhood. -/
def morphism {f : Z → Y} (hf : Continuous f)
    (pull : ∀ U : Opens Y, P.obj U →ₐ[K] Sec M (preimage hf U))
    (nat : ∀ {U V} (i : V ≤ U) (s : P.obj U),
      restrict (preimage_le hf i) (pull U s) = pull V (P.res i s))
    (loc : ∀ (U : Opens Y) x (h : f x ∈ U) (s : P.obj U),
      IsUnit (germ M ⟨x, h⟩ (pull U s)) →
      ∃ (W : Opens Y) (_ : f x ∈ W) (i : W ≤ U), IsUnit (P.res i s)) :
    RingedMap P.stalks M where
  pt := f
  cont := hf
  app U := (pull U).comp (a.equiv U).symm.toAlgHom
  natural := by
    intro U V i s
    change restrict (preimage_le hf i) (pull U ((a.equiv U).symm s)) =
      pull V ((a.equiv V).symm (restrict i s))
    rw [nat, a.symm_natural]
  localOnGerms := by
    intro U x h s hu
    have hv := (a.unit_iff ((a.equiv U).symm s) ⟨f x, h⟩).mpr (loc U x h _ hu)
    rwa [AlgEquiv.apply_symm_apply] at hv

end Source

variable [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {G : AffineGroup K A} {X : G.AlgebraAction R}
    [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] [PreirreducibleSpace Y]
    [IsDomain (E ⊗[K] A)] [∀ i, Algebra.FiniteType K (T i)]

set_option maxHeartbeats 420000 in
theorem hasMap_of_action (red : G.Reductive) (o : P.Patch R O) (ho : (O : Set Y).Nonempty)
    (i : ι) [IsDomain (T i ⊗[K] A)]
    {f : PrimeSpectrum (T i ⊗[K] A) → Y} (hf : Continuous f)
    (pull : ∀ U : Opens Y, P.obj U →ₐ[K] Sec (Product.source (T i) A) (preimage hf U))
    (nat : ∀ {U V} (j : V ≤ U) (s : P.obj U),
      restrict (preimage_le hf j) (pull U s) = pull V (P.res j s))
    (loc : ∀ (U : Opens Y) x (h : f x ∈ U) (s : P.obj U),
      IsUnit (germ (Product.source (T i) A) ⟨x, h⟩ (pull U s)) →
      ∃ (W : Opens Y) (_ : f x ∈ W) (j : W ≤ U), IsUnit (P.res j s))
    (pts : ∀ (p : PrimeSpectrum (T i)), p.asIdeal.IsMaximal →
      ∀ (hp : (a.charts i).pt p ∈ O) (g : G.Point K),
      ∃ h : f (Product.over p g) ∈ O,
        o.pt ⟨_, h⟩ = (Base.action X E).move g (o.pt ⟨_, hp⟩)) :
    Product.HasMap X o.identification (T i) := by
  let := local_of_cover a.charts a.cover
  exact Product.hasMap_of_points o.identification ho red (a.charts i)
    ⟨a.morphism (M := Product.source (T i) A) (f := f) hf pull nat loc, pts⟩

end
end Char2Atlas.GivenSheaf.Cover
