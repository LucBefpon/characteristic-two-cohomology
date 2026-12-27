import QuotAtlasProduct

/-! Final target quantifiers on a supplied sheaf. The designated open is
given by local algebra maps on a basis. The comparison with the product
action is on closed points. The field and all global coordinates are
constructed in the proof. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.ManuscriptEmbedding (Extension RationalCanonical)
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K R A B T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {F : G.Flag} {d : F.Data}

abbrev Further (X : G.AlgebraAction R) :=
  ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    (Y : Type) [TopologicalSpace Y] (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)],
    Action X L → Prop

def orbits (X : G.AlgebraAction R) : Further X :=
  fun _ _ _ _ _ _ Y _ L _ α =>
    (∀ Z, IsClosed Z → IsIrreducible Z → α.Invariant ⊤ Z → NormalAlong L Z) ∧
      (∀ y, NormalAlong L (α.orbitClosure y)) ∧ (CompactSpace Y → GlobalSections L)

def splittingOnly (X : G.AlgebraAction R) : Further X := fun _ _ _ _ _ _ _ _ _ _ _ => True

variable [CharP K 2] [Algebra.FiniteType K A]

def Additional (red : G.Reductive) (X : G.AlgebraAction R) (Q : Further X) : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
    Every red X E (fun Y _ L _ _ _ α => Q E Y L α)

theorem no_additional {red : G.Reductive} {C : R →+ R} (h : Simultaneous red d X C) :
    Additional red X (splittingOnly X) := by
  intro E _ _ _ _ _
  obtain ⟨_,_,_,_,_,_,_,ha⟩ := h E
  intro Y ι _ _ L T _ _ _ c cover O o ho
  let := local_of_cover c cover
  let := productDomain red E
  intro sep ext
  obtain ⟨α,hu,_⟩ := ha Y ι L T c cover O o ho sep ext
  exact ⟨α,hu,trivial⟩

/-- The output for every target with a given local open identification.
Q selects the additional normality and global section statements for 8.6. -/
def Embeddings (red : G.Reductive) (d : F.Data) (X : G.AlgebraAction R)
    (j : R →ₐ[K] A) (C : R →+ R) (Q : Further X) : Prop :=
  let U := charts j
  ∃ (_ : IsDomain R) (hu : (zariski U : Set (PrimeSpectrum R)).Nonempty),
    ∀ (E Y ι : Type) [Field E] [Algebra K E] [TopologicalSpace Y] [PreirreducibleSpace Y]
      (P : GivenSheaf K E Y) (T : ι → Subalgebra K E) [∀ i, IsFractionRing (T i) E]
      [∀ i, Algebra.FiniteType K (T i)] [∀ i, IsIntegrallyClosed (T i)]
      (a : P.Cover T) (O : Opens Y) (w : O ≃ₜ zariski U) (c : PieceMaps P w),
      letI := local_of_cover a.charts a.cover
      letI := productDomain red E
      letI : ∀ i, IsDomain (T i ⊗[K] A) := fun i => Product.chartDomain (T i) A
      ClosedDiagonal a.charts → ∀ f : ∀ i, PrimeSpectrum (T i ⊗[K] A) → Y,
      (∀ i, P.HasPullback (Product.source (T i) A) (f i)) →
      (∀ i, OnClosed X a w i (f i)) →
        letI := (c.scalar hu).toRingHom.toAlgebra
        letI := c.tower hu
        letI := c.fraction a hu
        let p := c.targetPatch hu a
        ∃ α : Action X P.stalks, (∀ β : Action X P.stalks, β = α) ∧
          (∀ i q g, f i (Product.over q g) = α.move g ((a.charts i).pt q)) ∧
          p.identification.Equivariant α (Base.action X E) ∧ Q E Y P.stalks α ∧
          ∃ (hs : α.Invariant ⊤ (O : Set Y)) (e : R ≃ₐ[K] P.obj O),
            e.toAlgHom = p.coord ∧
            (∀ i r, P.res (piece_le w i) (e r) = c.map i r) ∧
            (∀ (g : G.Point K) r, a.pullTo α g (U := O) (V := O)
              (fun _ h => hs g (Subgroup.mem_top _) h) (e r) = e (X.act g r)) ∧
            ∃ (D : E →+ E) (τ : Operator (Base.rings K R E) 1) (ψ : P.FMap),
              Extension C D ∧ RationalCanonical d X D ∧
              GivenSheaf.Result a p d α C D τ ψ ∧ (∀ r, ψ.app O (e r) = e (C r)) ∧
              ∀ ψ' : P.FMap, (∀ r, ψ'.app O (e r) = e (C r)) → ψ' = ψ

variable [IsAlgClosed K] [Algebra.FiniteType K B] {Y : G.AlgebraAction B}
    {y z : B →ₐ[K] K} {u : G.Point K} {f : T →ₐ[K] Y.firstInvariants} {N : ℕ}

theorem root_embeddings (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F N) (Z : G.AlgebraAction T)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f))
    {C : Untwist K T →+ Untwist K T} (h : GivenSheaf.All red d (Z.untwist red.smooth hf) C)
    {Q : Further (Z.untwist red.smooth hf)} (hq : Additional red (Z.untwist red.smooth hf) Q) :
    Embeddings red d (Z.untwist red.smooth hf) (Y.orbitRoot y f red.smooth) C Q := by
  let := red.domain
  let := source_domain red row
  let := source_finite red row
  let j := Y.orbitRoot y f red.smooth
  let X := Z.untwist red.smooth hf
  let U := charts j
  have hj : X.Equivariant G.leftRegular j := root_equivariant red.smooth Z hf he
  have hc := root_charts red e row Z hf he
  have hi := spectrum_image (root_injective red.smooth e row) hc
  have hb := root_functions red e row Z hf he
  have hu := open_nonempty hc G
  refine ⟨source_domain red row,hu,?_⟩
  intro E M ι _ _ _ _ P B _ _ _ a O w c
  let := local_of_cover a.charts a.cover
  let := productDomain red E
  let : ∀ i, IsDomain (B i ⊗[K] A) := fun i => Product.chartDomain (B i) A
  intro sep f' hp hm
  let := (c.scalar hu).toRingHom.toAlgebra
  let := c.tower hu
  let := c.fraction a hu
  let p := c.targetPatch hu a
  have ho := target_nonempty w hu
  have hw : Set.range p.pt = (zariski U : Set (PrimeSpectrum (Untwist K T))) := primeAt_range w
  have hi' : (Base.action X E).Invariant ⊤ (zariski U : Set (PrimeSpectrum (Untwist K T))) :=
    invariant_image hj hi
  choose m hm' ha using fun i => product_agreement a p red ho rfl i (hp i) (hm i)
  have maps : ∀ i, Product.HasMap X p.identification (B i) := fun i => ⟨m i,ha i⟩
  obtain ⟨D,hD,hr,τ,_,_,_,hall⟩ := h E
  obtain ⟨α,unique,ψ,result,_⟩ := hall M ι P B a O p ho sep maps
  obtain ⟨β,_,extra,_⟩ := (hq E).of_maps a.charts a.cover p.identification ho sep maps
  rw [unique β] at extra
  have act := p.identification.equivariant α (Base.action X E) sep a.cover hw hi'
  have bij : Function.Bijective p.coord := target_bijective a (c.identify hu a) (primeAt_range w) hb
  refine ⟨α,unique,?_,act,extra,act.invariant,AlgEquiv.ofBijective _ bij,rfl,
    c.target_piece a hu,target_pull a p α act.invariant,D,τ,ψ,hD,hr,result,result.base,result.unique⟩
  intro i q g
  rw [←hm' i]
  exact α.specializes p.identification sep a.cover i (ha i) q g

#print axioms root_embeddings

end
end QuotAtlas
