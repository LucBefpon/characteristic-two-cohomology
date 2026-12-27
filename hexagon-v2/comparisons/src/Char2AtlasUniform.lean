import Char2AtlasBaseCase
import Char2AtlasCommonOpen
import Char2AtlasGeometry

/-!
One splitting on the specified open, and unique extension as a sheaf operator
to every embedding with that open. Matching coordinates imply equivariance.
-/
namespace Char2Atlas
open TopologicalSpace CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (Extension RationalCanonical)
noncomputable section
set_option autoImplicit false

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {F : G.Flag} {d : F.Data}
    [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive} {C : R →+ R}

/-- The image condition chooses the same open in every target.
No action, splitting, or stability tests on a target are input data. -/
def OnOpens (red : G.Reductive) (d : F.Data) (X : G.AlgebraAction R) (C : R →+ R) : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
    letI := Base.localRings K R E
    let M := Base.rings K R E
    let β := Base.action X E
    ∃ D : E →+ E, Extension C D ∧ RationalCanonical d X D ∧
      ∃ τ : Operator M 1, Compatible d C D τ Base.self β τ ∧
      ∀ (W : Opens (PrimeSpectrum R)) (hs : β.Invariant ⊤ (W : Set (PrimeSpectrum R))),
        let υ := (openId M W).transport τ
        OpenSplitting d (β.onOpen hs) υ ∧
        Every red X E (fun Y _ L _ O o α =>
          ∃ σ : Operator L 1, Compatible d C D τ o α σ ∧
            ∀ hw : Set.range o.pt = (W : Set (PrimeSpectrum R)),
              o.Equivariant α β ∧ α.Invariant ⊤ (O : Set Y) ∧
              (o.intoOpen hw).Intertwines σ υ ∧
              ∀ σ' : Operator L 1, (o.intoOpen hw).Intertwines σ' υ → σ' = σ)

theorem Simultaneous.on_opens [IsDomain R] [Algebra.FiniteType K R] [IsIntegrallyClosed R]
    (h : Simultaneous red d X C) : OnOpens red d X C := by
  intro E _ _ _ _ _
  let := Base.localRings K R E
  obtain ⟨D, he, hd, τ, _, ht, _, hg⟩ := h E
  obtain ⟨σ₀, hb⟩ := hg.base
  have eq : τ = σ₀ := hb.unique τ (Base.self.intertwines ht ht)
  subst σ₀
  have rep := representatives (fun _ : Unit => Base.chart K R E)
    (fun p => ⟨(), Base.cover K R E p⟩)
  refine ⟨D, he, hd, τ, hb, fun W hs => ⟨hb.onOpen rep hs, ?_⟩⟩
  intro Y ι _ _ L T _ _ _ c cover O o ho
  let := local_of_cover c cover
  let := productDomain red E
  intro sep ext
  obtain ⟨α, hu, σ, hc⟩ := hg Y ι L T c cover O o ho sep ext
  refine ⟨α, hu, σ, hc, fun hw => ?_⟩
  have ha := o.equivariant α (Base.action X E) sep cover hw hs
  have hi := (o.intoOpen hw).intertwines hc.values ((openId _ W).transport_values ht)
  exact ⟨ha, ha.invariant, hi, fun _ h' => (o.intoOpen hw).unique ho h' hi⟩

end
end Char2Atlas
