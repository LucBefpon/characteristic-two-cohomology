import QuotAtlasOnOpen

/-! Specialization to the image of the unshifted orbit map.
The coordinates of the operator and the action are both computed on
global sections of the open. The same operator works for every embedding. -/
namespace QuotAtlas
open TopologicalSpace Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.ManuscriptEmbedding (Extension RationalCanonical)
noncomputable section
set_option autoImplicit false

variable {K A B R T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    [CharP K 2] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {F : G.Flag} {d : F.Data}

/-- Output only. The open is determined by j, even before choosing a
function field or a target. -/
def QuotientSplitting (red : G.Reductive) (d : F.Data) (X : G.AlgebraAction R)
    (j : R →ₐ[K] A) (C : R →+ R) : Prop :=
  let U := charts j
  let W := zariski U
  (W : Set (PrimeSpectrum R)).Nonempty ∧
  ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
    letI := Base.localRings K R E
    let M := Base.rings K R E
    let β := Base.action X E
    ∃ (D : E →+ E) (τ : Operator M 1) (hs : β.Invariant ⊤ (W : Set (PrimeSpectrum R))),
      let υ := (openId M W).transport τ
      Extension C D ∧ RationalCanonical d X D ∧ Compatible d C D τ Base.self β τ ∧
      OpenSplitting d (β.onOpen hs) υ ∧
      (∃ k : R ≃ₐ[K] Sec (openRings K E U) ⊤,
        (∀ a, k a = onQuotient E U (restrictGlobal K U a)) ∧
        (∀ a, υ.app ⊤ (k a) = k (C a)) ∧
        (∀ (g : G.Point K) a, (β.onOpen hs).pullTo g (U := ⊤) (V := ⊤)
          (fun _ _ => trivial) (k a) = k (X.act g a))) ∧
      Every red X E (fun Y _ L _ O o α =>
        ∃ σ : Operator L 1, Compatible d C D τ o α σ ∧
          ∀ hw : Set.range o.pt = (W : Set (PrimeSpectrum R)),
            o.Equivariant α β ∧ α.Invariant ⊤ (O : Set Y) ∧
            (o.intoOpen hw).Intertwines σ υ ∧
            ∀ σ' : Operator L 1, (o.intoOpen hw).Intertwines σ' υ → σ' = σ)

variable [IsAlgClosed K] [Algebra.FiniteType K B] {Y : G.AlgebraAction B}
    {y z : B →ₐ[K] K} {u : G.Point K} {f : T →ₐ[K] Y.firstInvariants} {N : ℕ}

set_option maxHeartbeats 720000 in
theorem root_splitting (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F N) (Z : G.AlgebraAction T)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f))
    {C : Untwist K T →+ Untwist K T} (h : OnOpens red d (Z.untwist red.smooth hf) C) :
    QuotientSplitting red d (Z.untwist red.smooth hf) (Y.orbitRoot y f red.smooth) C := by
  let := red.domain
  let := source_domain red row
  let := source_finite red row
  let j := Y.orbitRoot y f red.smooth
  let X := Z.untwist red.smooth hf
  let W := zariski (charts j)
  have hj : X.Equivariant G.leftRegular j := root_equivariant red.smooth Z hf he
  have hc := root_charts red e row Z hf he
  have hi := spectrum_image (root_injective red.smooth e row) hc
  have hb := root_functions red e row Z hf he
  refine ⟨open_nonempty hc G,?_⟩
  intro E _ _ _ _ _
  let := Base.localRings K (Untwist K T) E
  have hs : (Base.action X E).Invariant ⊤ (W : Set (PrimeSpectrum (Untwist K T))) :=
    invariant_image hj hi
  obtain ⟨D,he',hd,τ,ht,hw⟩ := h E
  obtain ⟨ho,hall⟩ := hw W hs
  exact ⟨D,τ,hs,he',hd,ht,ho,⟨(AlgEquiv.ofBijective _ hb).trans (onQuotient E _),
    fun _ => rfl,quotient_split he' ht.values,quotient_pull hs⟩,hall⟩

#print axioms root_splitting

end
end QuotAtlas
