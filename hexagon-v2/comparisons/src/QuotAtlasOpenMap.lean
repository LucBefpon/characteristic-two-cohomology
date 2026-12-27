import QuotAtlasStalkIso
import QuotAtlasTarget

/-! A given locally ringed open immersion supplies the local data for
Embeddings. Q and E are independent fields. No map between them or
global functions on the image appears among the hypotheses. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000

variable {K R E Q Y ι : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]
    [TopologicalSpace Y] {U : Set R} {P : GivenSheaf K E Y}
    {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (a : P.Cover T) (F : RingedMap P.stalks (openRings K Q U))
    (hf : Topology.IsOpenEmbedding F.pt) (hs : StalkIso F)

def insideEquiv (V : Opens Y) (hv : (V : Set Y) ⊆ Set.range F.pt) :
    P.obj V ≃ₐ[K] Sec (openRings K Q U) (preimage F.cont V) :=
  (a.equiv V).trans (AlgEquiv.ofBijective _ (interior_bijective
    (representatives a.charts a.cover) hf hs hv))

theorem inside_pull (V : Opens Y) (hv : (V : Set Y) ⊆ Set.range F.pt) (r : R) :
    F.app V (a.equiv V ((insideEquiv a F hf hs V hv).symm
      (restrict le_top (openCoord K Q U r)))) = restrict le_top (openCoord K Q U r) :=
  (insideEquiv a F hf hs V hv).apply_symm_apply _

theorem inside_away (V : Opens Y) (hv : (V : Set Y) ⊆ Set.range F.pt) (b : R)
    (hb : basicOpen b ≤ zariski U) (hp : ∀ x, F.pt x ∈ V ↔ x.val ∈ basicOpen b) :
    let j := (insideEquiv a F hf hs V hv).symm.toAlgHom.comp
      ((restrict le_top).comp (openCoord K Q U))
    letI := j.toRingHom.toAlgebra
    IsLocalization.Away b (P.obj V) := by
  intro j
  let := j.toRingHom.toAlgebra
  let L := Base.rings K R Q
  let ι := subspaceMap L (zariski U)
  have eq : preimage F.cont V = preimage ι.cont (basicOpen b) := SetLike.ext hp
  let v := sameSections (openRings K Q U) eq.le eq.ge
  let d := AlgEquiv.ofBijective (ι.app (basicOpen b)) (subspace_sections L hb)
  let e := (d.trans v).trans (insideEquiv a F hf hs V hv).symm
  let := (baseOn (Base.regular K R Q) (show basicOpen b ≤ ⊤ from le_top)).toRingHom.toAlgebra
  let : IsLocalization.Away b (Sec L (basicOpen b)) :=
    Base.away K Q b (basicOpen b) (fun _ => Iff.rfl)
  let g : Sec L (basicOpen b) ≃ₐ[R] P.obj V :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun _ => rfl)
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers b) g

include hs in
theorem pieces_of_immersion :
    let O : Opens Y := ⟨Set.range F.pt,hf.isOpen_range⟩
    let w : O ≃ₜ zariski U := hf.isEmbedding.toHomeomorph.symm
    ∃ c : PieceMaps P w, ∀ (i : U × R) (r : R),
      F.app (piece w i) (a.equiv _ (c.map i r)) = restrict le_top (openCoord K Q U r) := by
  intro O w
  let m (V : Opens Y) (h : V ≤ O) := (insideEquiv a F hf hs V h).symm.toAlgHom.comp
    ((restrict le_top).comp (openCoord K Q U))
  have pull (V : Opens Y) (h : V ≤ O) (r : R) :
      F.app V (a.equiv V (m V h r)) = restrict le_top (openCoord K Q U r) :=
    inside_pull a F hf hs V h r
  refine ⟨⟨fun i => m _ (piece_le w i),?_,?_⟩,fun i => pull _ (piece_le w i)⟩
  · intro i
    apply inside_away a F hf hs _ (piece_le w i)
    · exact fun _ h => (primeAt_range w).subset (piece_full w i h)
    intro x
    let y : O := w.symm x
    have eq : primeAt w y = x.val := congrArg Subtype.val (w.apply_symm_apply x)
    exact (piece_mem w i y).trans (by rw [eq])
  intro i j r
  let V := piece w i ⊓ piece w j
  apply (a.equiv V).injective
  apply interior_injective hs (V := V) (inf_le_left.trans (piece_le w i) : V ≤ O)
  rw [a.natural,a.natural,←F.natural,←F.natural,pull,pull]
  rfl

variable [PreirreducibleSpace Y] [IsDomain R]

include hs in
theorem coordinates_of_immersion (hu : (zariski U : Set (PrimeSpectrum R)).Nonempty) :
    let O : Opens Y := ⟨Set.range F.pt,hf.isOpen_range⟩
    let w : O ≃ₜ zariski U := hf.isEmbedding.toHomeomorph.symm
    ∃ c : PieceMaps P w,
      letI := (c.scalar hu).toRingHom.toAlgebra
      ∀ r : R, F.app O (a.equiv _ ((c.targetPatch hu a).coord r)) =
        restrict le_top (openCoord K Q U r) := by
  intro O w
  obtain ⟨c,pull⟩ := pieces_of_immersion a F hf hs
  refine ⟨c,?_⟩
  let := (c.scalar hu).toRingHom.toAlgebra
  intro r
  let s := (insideEquiv a F hf hs O (Set.Subset.refl _)).symm
    (restrict le_top (openCoord K Q U r))
  have hs' : F.app O (a.equiv O s) = restrict le_top (openCoord K Q U r) :=
    inside_pull a F hf hs O (Set.Subset.refl _) r
  rw [←c.unique_glue a hu r s]
  · exact hs'
  intro i
  apply (a.equiv (piece w i)).injective
  apply interior_injective hs (V := piece w i) (piece_le w i)
  rw [a.natural,←F.natural,hs',pull]
  rfl

#print axioms inside_away
#print axioms pieces_of_immersion
#print axioms coordinates_of_immersion

end
end QuotAtlas
