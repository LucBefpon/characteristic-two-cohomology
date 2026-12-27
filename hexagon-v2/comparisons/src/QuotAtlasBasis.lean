import QuotAtlasOnOpen
import Char2AtlasQuasiDescent

/-!
A target Y is supplied with its own sheaf P, an open O, a homeomorphism
O ≃ W, and the algebraic part of this open identification on a basis.
The basis is D(st), s in the defining family of W and t arbitrary.
There is no global coordinate map, equivariance of functions, choice
of function-field map or localization at general points among the data.
-/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas
noncomputable section
set_option autoImplicit false

variable {K R E Y : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    [TopologicalSpace Y] {O V : Opens Y} {U : Set R} {P : GivenSheaf K E Y}

def basicFactor (i : U × R) : R := i.1.val * i.2

def primeAt (w : O ≃ₜ zariski U) (x : O) : PrimeSpectrum R := (w x).val

theorem primeAt_open (w : O ≃ₜ zariski U) : Topology.IsOpenEmbedding (primeAt w) :=
  (zariski U).isOpenEmbedding'.comp w.isOpenEmbedding

theorem primeAt_range (w : O ≃ₜ zariski U) :
    Set.range (primeAt w) = (zariski U : Set (PrimeSpectrum R)) := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    exact (w x).property
  intro h
  exact ⟨w.symm ⟨q,h⟩,congrArg Subtype.val (w.apply_symm_apply ⟨q,h⟩)⟩

def piece (w : O ≃ₜ zariski U) (i : U × R) : Opens Y :=
  overBasic (primeAt_open w) (basicFactor i)

theorem piece_le (w : O ≃ₜ zariski U) (i : U × R) : piece w i ≤ O :=
  overBasic_le _ _

theorem piece_mem (w : O ≃ₜ zariski U) (i : U × R) (x : O) :
    x.val ∈ piece w i ↔ primeAt w x ∈ basicOpen (basicFactor i) := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact (show y = x from Subtype.ext h) ▸ (show primeAt w y ∈ basicOpen (basicFactor i) from hy)
  exact fun h => ⟨x,h,rfl⟩

theorem piece_full (w : O ≃ₜ zariski U) (i : U × R) :
    (basicOpen (basicFactor i) : Set (PrimeSpectrum R)) ⊆ Set.range (primeAt w) := by
  rw [primeAt_range]
  exact fun p hp => (mem_zariski p).mpr ⟨i.1.val,i.1.property,basicOpen_mul_le_left _ _ hp⟩

theorem piece_basis (w : O ≃ₜ zariski U) (x : O) (hx : x.val ∈ V) :
    ∃ i : U × R, x.val ∈ piece w i ∧ piece w i ≤ V := by
  obtain ⟨b,hb,hs,_⟩ := GivenSheaf.Patch.basis (primeAt_open w) x hx
  obtain ⟨a,ha,hn⟩ := (mem_zariski _).mp (w x).property
  let i : U × R := (⟨a,ha⟩,b)
  refine ⟨i,(piece_mem w i x).mpr ?_,?_⟩
  · rw [basicFactor,basicOpen_mul]
    exact ⟨hn,hb⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hs ⟨z,basicOpen_mul_le_right _ _ hz,rfl⟩

theorem piece_nonempty (w : O ≃ₜ zariski U) (hu : (zariski U : Set (PrimeSpectrum R)).Nonempty) :
    ∃ i : U × R, (piece w i : Set Y).Nonempty := by
  obtain ⟨p,hp⟩ := hu
  let x := w.symm ⟨p,hp⟩
  obtain ⟨i,hi,_⟩ := piece_basis w x x.property
  exact ⟨i,x.val,hi⟩

/-- The algebra part of the given open immersion, on principal pieces.
All agreements refer only to the generators from the ambient ring. -/
structure PieceMaps (P : GivenSheaf K E Y) (w : O ≃ₜ zariski U) where
  map : ∀ i : U × R, R →ₐ[K] P.obj (piece w i)
  localizes : ∀ i, letI := (map i).toRingHom.toAlgebra
                  IsLocalization.Away (basicFactor i) (P.obj (piece w i))
  agree : ∀ i j a, P.res (inf_le_left : piece w i ⊓ piece w j ≤ piece w i) (map i a) =
    P.res inf_le_right (map j a)

namespace PieceMaps
variable {w : O ≃ₜ zariski U} (c : PieceMaps P w)

/-- A pre-existing patch gives just such local maps. -/
def fromPatch [Algebra R E] (p : P.Patch R O) (w : O ≃ₜ zariski U)
    (he : p.pt = primeAt w) : PieceMaps P w where
  map i := (P.res (piece_le w i)).comp p.coord
  localizes i := by
    obtain ⟨pt,emb,coord,value,principal⟩ := p
    change pt = _ at he
    subst pt
    exact principal (basicFactor i) (piece_full w i)
  agree i j a := by rw [AlgHom.comp_apply,AlgHom.comp_apply,P.comp,P.comp]

/-- Non-vacuity for the open of Spec R itself. -/
def original [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] [IsDomain R]
    (U : Set R) : PieceMaps (GivenSheaf.concrete (Base.rings K R E))
      (Homeomorph.refl (zariski U)) :=
  fromPatch (patch K E U) _ rfl

theorem unit_on (i : U × R) {b : R} (h : basicOpen (basicFactor i) ≤ basicOpen b) :
    IsUnit (c.map i b) := by
  let := (c.map i).toRingHom.toAlgebra
  let : IsLocalization.Away (basicFactor i) (P.obj (piece w i)) := c.localizes i
  exact (basicOpen_le_basicOpen_iff_algebraMap_isUnit (S := P.obj (piece w i))).mp h

#print axioms original
#print axioms piece_basis
#print axioms unit_on

end PieceMaps
end
end QuotAtlas
