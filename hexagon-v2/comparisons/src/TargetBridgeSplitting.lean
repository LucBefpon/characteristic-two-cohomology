import TargetBridgeResult
import TargetBridgeProductValue
import TargetBridgeTranslations
import QuotAtlasSplitting

/-! Combine the quotient theorem and its splitting with the actual target.
The same ψ works for every choice of a source fraction field and every
source operator with the given coordinate values. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.AffineGroup
open Char2Atlas QuotAtlas
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000

variable {K R A Y D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] [∀ y, IsIntegrallyClosed (P.stalk y)]
    [CharP K 2] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    {red : G.Reductive} {B : G.Flag} {d : B.Data} {C : R →+ R} {H : Further X}
    {b : Binary P (Spec K A) M} {a : Hom M P} (aff : AffineOpens P)

theorem AffineOpens.embedding (hs : Separated P)
    {i : Hom (openSpec K (zariski (OrbitOpen.charts j))) P}
    (hi : i.IsOpenImmersion) (he : Equivariant X b a i)
    (up : Embeddings red d X j C H) (sq : QuotientSplitting red d X j C) :
    let h := aff.locally
    let g := h.generic
    let c := g.cover h
    let U := OrbitOpen.charts j
    letI := local_of_cover c.charts c.cover
    ∃ (_ : Algebra R g.E) (_ : IsScalarTower K R g.E) (_ : IsFractionRing R g.E)
      (p : g.sheaf.Patch R hi.image) (α : Action X g.sheaf.stalks)
      (F : g.E →+ g.E) (τ : Operator (Base.rings K R g.E) 1) (ψ : g.sheaf.FMap),
      p.pt = primeAt hi.param.symm ∧ Function.Bijective p.coord ∧
      (∀ r, i.pull hi.image (p.coord r) = openSection K (preimage i.cont hi.image) r) ∧
      (∀ v y, atGroup b a v y = α.move v y) ∧ H g.E Y g.sheaf.stalks α ∧
      GivenSheaf.Result c p d α C F τ ψ ∧
      (letI := productDomain red g.E
       letI : ∀ t, IsDomain (g.T h t ⊗[K] A) := fun t => Product.chartDomain (g.T h t) A
       ∀ t, ((g.onProduct h b a t).toRinged (FractionRing (g.T h t ⊗[K] A)) g h).Agrees
         p.identification (Product.intoField (g.T h t) A) (Product.rational X g.E)) ∧
      (∀ t (v : G.Point K) (V W : Opens Y) (m : ∀ y ∈ W, α.move v y ∈ V),
        ∃ k : preimage (g.chartMap h t).cont W ≤ preimage (g.slice h b a t v).cont V,
          ∀ s : P.obj V, (g.chartMap h t).pull W (c.pullTo α v m s) =
            (Spec K (g.T h t)).res k ((g.slice h b a t v).pull V s)) ∧
      ∀ (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q],
        letI := Base.localRings K R Q
        let β := Base.action X Q
        (∃ (w : β.Invariant ⊤ (zariski U : Set (PrimeSpectrum R)))
          (σ : Operator (openRings K Q U) 1),
          OpenSplitting d (β.onOpen w) σ ∧
          ∀ r, σ.app ⊤ (openCoord K Q U r) = openCoord K Q U (C r)) ∧
        ∀ σ : Operator (openRings K Q U) 1,
          (∀ r, σ.app ⊤ (openCoord K Q U r) = openCoord K Q U (C r)) →
          ∀ φ : g.sheaf.FMap,
            (∀ (V : Opens Y) (s : P.obj V), i.onSections Q V (φ.app V s) =
              σ.app (preimage i.cont V) (i.onSections Q V s)) ↔ φ = ψ := by
  intro h g c U
  let := local_of_cover c.charts c.cover
  obtain ⟨al,tw,fr,p,α,e,F,τ,ψ,pt,ee,coord,_,move,_,extra,_,_,hr,_⟩ :=
    aff.result hs hi he up
  have bij : Function.Bijective p.coord := ee ▸ (show Function.Bijective e.toAlgHom from e.bijective)
  have ho : (hi.image : Set Y).Nonempty := target_nonempty hi.param.symm sq.1
  refine ⟨al,tw,fr,p,α,F,τ,ψ,pt,bij,coord,move,extra,hr,?_,?_,?_⟩
  · let := productDomain red g.E
    let : ∀ t, IsDomain (g.T h t ⊗[K] A) := fun t => Product.chartDomain (g.T h t) A
    exact fun t => g.product_agrees h hi p coord ho he t
  · intro t v V W m
    exact ⟨g.slice_le h α move t v m,g.slice_pull h α move hi p coord ho he t v m⟩
  intro Q _ _ _ _ _
  let := Base.localRings K R Q
  obtain ⟨_,t,w,_,_,_,op,⟨k,hk,hC,_⟩,_⟩ := sq.2 Q
  let σ := (openId (Base.rings K R Q) (zariski U)).transport t
  have hs' (r : R) : σ.app ⊤ (openCoord K Q U r) = openCoord K Q U (C r) :=
    (congrArg (σ.app ⊤) (hk r).symm).trans ((hC r).trans (hk (C r)))
  let L := i.toRinged Q g h
  let : IsDomain R := up.choose
  have hc (r : R) : L.app hi.image (c.equiv _ (p.coord r)) = restrict le_top (openCoord K Q U r) :=
    (ringed_coord_iff i Q g h _ r).mpr (coord r)
  refine ⟨⟨w,σ,op,hs'⟩,?_⟩
  intro σ' hσ' φ
  have eq := (pulls_original i g h φ σ').symm.trans
    (pulls_iff c L (hi.stalks Q g h) (O := hi.image) (Set.ext fun _ => Iff.rfl)
      (e := p.coord) (ψ := φ) hc hσ')
  exact ⟨fun hφ => hr.unique φ (eq.mp hφ),fun hφ => eq.mpr (by rw [hφ]; exact hr.base)⟩

#print axioms AffineOpens.embedding

end
end TargetBridge
