import Char2AtlasIdeals
import PhaseTwo.ManuscriptAtlasSplitting

/-!
From the release theorem on every affine chart to a unique compatible
splitting of the sheaf on every space covered by such charts.
-/
namespace Char2Atlas
open TopologicalSpace
open CharTwo CharTwo.AffineGroup CharTwo.Vertex.FRegular
open PhaseTwo.ManuscriptEmbedding
open PhaseTwo.ManuscriptEmbedding.Atlas (Embedding ClosedStable BClosed Splitting)
noncomputable section
set_option autoImplicit false

variable {K E Y ι A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {C : R →+ R} {D : E →+ E} {L : Y → Subalgebra K E} {T : ι → Subalgebra K E}

def OnCharts (c : ∀ i, Affine L (T i)) (D : E →+ E) (σ : Operator L 1) : Prop :=
  ∀ i (a : T i) (x : (c i).domain),
    (σ.app (c i).domain ((c i).coordEquiv a)).val x = D (a : E)

theorem OnCharts.unique {c : ∀ i, Affine L (T i)} {σ τ : Operator L 1}
    (hσ : OnCharts c D σ) (hτ : OnCharts c D τ)
    (cover : ∀ y : Y, ∃ i, y ∈ (c i).domain) : σ = τ :=
  σ.unique c cover fun i a => sec_ext fun x => (hσ i a x).trans (hτ i a x).symm

def Preserves (σ : Operator L 1) [∀ y, IsLocalRing (L y)] (Z : Set Y) : Prop :=
  ∀ (U : Opens Y) (s : Sec L U), s ∈ vanishing L Z U → σ.app U s ∈ vanishing L Z U

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

/-- The two *input* tests for which the release supplies ideal compatibility. -/
def TestedIdeal (d : F.Data) (X : G.AlgebraAction R) {B : Subalgebra K E} (J : Ideal B) :
    Prop :=
  (J.IsRadical ∧ ClosedStable X ⊤ J) ∨ (Divisor J ∧ BClosed d X J)

theorem TestedIdeal.radical {B : Subalgebra K E} {J : Ideal B} (h : TestedIdeal d X J) :
    J.IsRadical := h.elim (·.1) fun hp => hp.1.1.isRadical

/-- Only charts through Z are relevant. No equation on a Z-free chart is required. -/
def Tested (d : F.Data) (X : G.AlgebraAction R) (c : ∀ i, Affine L (T i))
    (Z : Set Y) : Prop :=
  ∀ y ∈ Z, ∃ i, y ∈ (c i).domain ∧ ∃ J : Ideal (T i), TestedIdeal d X J ∧
    ∀ p, (c i).pt p ∈ Z ↔ J ≤ p.asIdeal

theorem compatible_of_local [∀ i, IsFractionRing (T i) E] [∀ y, IsLocalRing (L y)]
    (hd : FLinear 1 D) (hr : Regular L D) (c : ∀ i, Affine L (T i))
    (hi : ∀ i (J : Ideal (T i)), TestedIdeal d X J →
        ∀ a ∈ J, ∃ u ∈ J, D (a : E) = (u : E))
    {Z : Set Y} (hz : Tested d X c Z) : Preserves (descend hd hr) Z := by
  intro U s hs
  apply mem_vanishing.mpr
  rintro ⟨y, hy⟩ hZ
  obtain ⟨i, ⟨p, he⟩, J, hj, ht⟩ := hz y hZ
  subst y
  have h := (c i).localized_of_vanishing hj.radical ht hs p hy
  obtain ⟨b, a, hb, he, ha⟩ := localIdeal_preserve hd (hi i J hj) h
  exact ((c i).zero_germ _ p hy).mpr ⟨b, a, hb, he, (ht p).mp hZ ha⟩

/-- Conclusions for one and the same field map, simultaneously on *all* covered spaces.
The uniqueness clause asks a competitor only for its values on affine coordinates. -/
def Glues (d : F.Data) (X : G.AlgebraAction R) (D : E →+ E) : Prop :=
  ∀ (Y ι : Type) [TopologicalSpace Y] (L : Y → Subalgebra K E)
    (T : ι → Subalgebra K E) [∀ i, IsFractionRing (T i) E] [∀ i, Algebra.FiniteType K (T i)]
    [∀ i, IsIntegrallyClosed (T i)] (c : ∀ i, Affine L (T i))
    (cover : ∀ y : Y, ∃ i, y ∈ (c i).domain), (∀ i, Embedding X (T i)) →
    letI := local_of_cover c cover
    ∃ σ : Operator L 1, σ.Normalized ∧
      (∀ U (s : Sec L U) (x : U), (σ.app U s).val x = D (s.val x)) ∧
      (∀ (Z : Set Y), Tested d X c Z → Preserves σ Z) ∧
      (∀ τ : Operator L 1, OnCharts c D τ → τ = σ)

theorem glue_splitting (h : Splitting d X C)
    (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] :
    ∃ D : E →+ E, Extension C D ∧ RationalCanonical d X D ∧ Glues d X D := by
  obtain ⟨_, _, hall⟩ := h.all
  obtain ⟨D, he, hd, hc⟩ := hall E
  refine ⟨D, he, hd, ?_⟩
  intro Y ι _ L T _ _ _ c cover test
  let := local_of_cover c cover
  have hr : Regular L D := by
    intro y z hz
    obtain ⟨i, p, rfl⟩ := cover y
    obtain ⟨u, _, _, hu, _, _⟩ := hc (T i) (test i)
    rw [(c i).localRing] at hz ⊢
    exact germ_preserve hd.linear (fun a => (hu a) ▸ (u a).property) hz
  have hi (i : ι) (J : Ideal (T i)) (hj : TestedIdeal d X J) :
      ∀ a ∈ J, ∃ u ∈ J, D (a : E) = (u : E) := by
    obtain ⟨u, _, _, hu, hg, hb⟩ := hc (T i) (test i)
    intro a ha
    refine ⟨u a, ?_, (hu a).symm⟩
    exact hj.elim (fun hJ => hg J hJ.1 hJ.2 a ha) (fun hJ => hb J hJ.1 hJ.2 a ha)
  have hv : OnCharts c D (descend hd.linear hr) := fun _ _ _ => rfl
  exact ⟨descend hd.linear hr, descend_normalized hd.linear hr hd.one,
    fun _ _ _ => rfl, fun _ => compatible_of_local hd.linear hr c hi,
    fun _ ht => ht.unique hv cover⟩

end
end Char2Atlas
