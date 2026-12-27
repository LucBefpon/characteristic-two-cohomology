import FrobBridgeAtTarget
import QuotAtlasEmbeddings

/-! Quantify over the actual open immersions. The target field structure,
coordinate patch, action and extension are all outputs. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas Space
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.ManuscriptEmbedding (Extension RationalCanonical)
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A R Q : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing R] [Algebra K R] [IsDomain R]
    [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]
    {G : AffineGroup K A} {red : G.Reductive} {B : G.Flag} {d : B.Data}
    {X : G.AlgebraAction R} {C : R →+ R} {j : R →ₐ[K] A} {H : Further X}

def Targets (red : G.Reductive) (d : B.Data) (X : G.AlgebraAction R)
    (j : R →ₐ[K] A) (C : R →+ R) (H : Further X)
    (hu : (zariski (charts j) : Set (PrimeSpectrum R)).Nonempty)
    (σ : Operator (openRings K Q (charts j)) 1) : Prop :=
  ∀ (E Y ι : Type) [Field E] [Algebra K E] [TopologicalSpace Y] [PreirreducibleSpace Y]
    (P : GivenSheaf K E Y) (T : ι → Subalgebra K E) [∀ i, IsFractionRing (T i) E]
    [∀ i, Algebra.FiniteType K (T i)] [∀ i, IsIntegrallyClosed (T i)]
    (a : P.Cover T) (F : RingedMap P.stalks (openRings K Q (charts j)))
    (hf : Topology.IsOpenEmbedding F.pt), StalkIso F →
    let O : Opens Y := ⟨Set.range F.pt,hf.isOpen_range⟩
    let w : O ≃ₜ zariski (charts j) := hf.isEmbedding.toHomeomorph.symm
    letI := local_of_cover a.charts a.cover
    letI := productDomain red E
    letI : ∀ i, IsDomain (T i ⊗[K] A) := fun i => Product.chartDomain (T i) A
    ClosedDiagonal a.charts → ∀ f : ∀ i, PrimeSpectrum (T i ⊗[K] A) → Y,
      (∀ i, P.HasPullback (Product.source (T i) A) (f i)) →
      (∀ i, OnClosed X a w i (f i)) →
      ∃ c : PieceMaps P w,
        letI := (c.scalar hu).toRingHom.toAlgebra
        letI := c.tower hu
        letI := c.fraction a hu
        let p := c.targetPatch hu a
        (∀ r, F.app O (a.equiv O (p.coord r)) = restrict le_top (openCoord K Q (charts j) r)) ∧
        ∃ α : Action X P.stalks, (∀ β : Action X P.stalks, β = α) ∧
          (∀ i q g, f i (Product.over q g) = α.move g ((a.charts i).pt q)) ∧
          p.identification.Equivariant α (Base.action X E) ∧ H E Y P.stalks α ∧
          ∃ (hi : α.Invariant ⊤ (O : Set Y)) (e : R ≃ₐ[K] P.obj O),
            e.toAlgHom = p.coord ∧
            (∀ i r, P.res (piece_le w i) (e r) = c.map i r) ∧
            (∀ (g : G.Point K) r, a.pullTo α g (U := O) (V := O)
              (fun _ h => hi g (Subgroup.mem_top _) h) (e r) = e (X.act g r)) ∧
            ∃ (D : E →+ E) (τ : Operator (Base.rings K R E) 1) (ψ : P.FMap),
              Extension C D ∧ RationalCanonical d X D ∧ AtTarget a F σ p d α C D τ ψ

theorem all_targets (h : Embeddings red d X j C H)
    (hu : (zariski (charts j) : Set (PrimeSpectrum R)).Nonempty)
    (σ : Operator (openRings K Q (charts j)) 1)
    (hσ : ∀ r, σ.app ⊤ (openCoord K Q (charts j) r) = openCoord K Q (charts j) (C r)) :
    Targets red d X j C H hu σ := by
  intro E Y ι _ _ _ _ P T _ _ _ a F hf hs O w
  let := local_of_cover a.charts a.cover
  let := productDomain red E
  let : ∀ i, IsDomain (T i ⊗[K] A) := fun i => Product.chartDomain (T i) A
  intro sep f hp hm
  obtain ⟨_,_,all⟩ := h
  obtain ⟨c,he⟩ := coordinates_of_immersion a F hf hs hu
  refine ⟨c,?_⟩
  let := (c.scalar hu).toRingHom.toAlgebra
  let := c.tower hu
  let := c.fraction a hu
  obtain ⟨α,u,act,eqv,extra,inv,e,coord,localEq,pull,D,τ,ψ,hext,hd,hr,_⟩ :=
    all E Y ι P T a O w c sep f hp hm
  exact ⟨he,α,u,act,eqv,extra,inv,e,coord,localEq,pull,D,τ,ψ,hext,hd,
    atTarget a F hs (O := O) (Set.ext fun _ => Iff.rfl)
      (o := c.targetPatch hu a) he σ hσ hr⟩

#print axioms all_targets

end
end FrobBridge
