import Char2AtlasProductField

/-!
The geometric product hypothesis is equivalent to a unique actual
morphism on the Zariski sheaves agreeing on the original coordinates.
-/
namespace Char2Atlas
open TopologicalSpace CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding.ChartModel (translate_one)
open PhaseTwo.ManuscriptEmbedding (translate)
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E Y ι A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R}
    {L : Y → Subalgebra K E} {T : ι → Subalgebra K E} {B : Subalgebra K E} {O : Opens Y}
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [IsDomain (E ⊗[K] A)] [PreirreducibleSpace Y] [∀ y, IsLocalRing (L y)]
    [∀ i, IsFractionRing (T i) E] {c : ∀ i, Affine L (T i)}
    (o : Identification L (Base.rings K R E) O)

namespace Product

abbrev source (B : Subalgebra K E) (A : Type) [CommRing A] [Algebra K A] [IsDomain (B ⊗[K] A)] :=
  Base.rings K (B ⊗[K] A) (FractionRing (B ⊗[K] A))

/-- The existence input has no uniqueness or local-ring extension condition. -/
def HasMap (X : G.AlgebraAction R) (o : Identification L (Base.rings K R E) O)
    (B : Subalgebra K E) : Prop :=
  letI := chartDomain B A
  ∃ F : RingedMap L (source B A), F.Agrees o (intoField B A) (rational X E)

theorem identity_center (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (i : ι) (he : Extends X L (T i)) (p : PrimeSpectrum (T i)) :
    Center (S := Localization.AtPrime (over p (1 : G.Point K)).asIdeal) L
      (localIn (over p (1 : G.Point K))) (rational X E) ((c i).pt p) := by
  obtain ⟨y, hy⟩ := he (over p 1)
  have hh := evaluate (c i) p 1 hy
  rw [show (translate X E 1).toRingHom = RingHom.id E from RingHom.ext fun _ => translate_one _] at hh
  have eq := sep.unique_center cover (j := (L ((c i).pt p)).val.toRingHom)
    Subtype.val_injective hh (Center.self _ _)
  exact eq ▸ hy

omit [∀ y, IsLocalRing (L y)] in
theorem map_center [IsDomain (B ⊗[K] A)] (rep : Representatives L)
    {F : RingedMap L (source B A)} (h : F.Agrees o (intoField B A) (rational X E))
    (p : PrimeSpectrum (B ⊗[K] A)) :
    Center (S := Localization.AtPrime p.asIdeal) L (localIn p) (rational X E) (F.pt p) :=
  (centers p _).mpr (F.center o rep h p)

omit [∀ y, IsLocalRing (L y)] in
theorem of_map (rep : Representatives L) (h : HasMap X o B) : Extends X L B := by
  let := chartDomain B A
  obtain ⟨F, hF⟩ := h
  exact fun p => ⟨F.pt p, map_center o rep hF p⟩

set_option maxHeartbeats 480000 in
theorem unique_map [∀ i, Algebra.FiniteType K (T i)]
    (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (ho : (O : Set Y).Nonempty) (i : ι) (he : Extends X L (T i)) :
    letI := chartDomain (T i) A
    ∃! F : RingedMap L (source (T i) A), F.Agrees o (intoField (T i) A) (rational X E) := by
  let := chartDomain (T i) A
  let S := (T i) ⊗[K] A
  let Q := FractionRing S
  let := Base.localRings K S Q
  have h : ∀ x, ∃ j, x ∈ ((fun _ : Unit => Base.chart K S Q) j).domain :=
    fun p => ⟨(), Base.cover K S Q p⟩
  apply (map_iff_centers o (M := source (T i) A)
    (intoField (T i) A).injective (same_scalars (X := X)) sep cover
    (d := fun _ : Unit => Base.chart K S Q) h).mpr
  constructor
  · intro p
    obtain ⟨y, hy⟩ := he p
    exact ⟨y, (centers p y).mp hy⟩
  · have hg := (c i).generic_in ho
    have hc := identity_center sep cover i he ⊥
    exact ⟨over ⊥ (1 : G.Point K), _, hg, (centers _ _).mp hc⟩

theorem extends_iff_map [∀ i, Algebra.FiniteType K (T i)]
    (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (ho : (O : Set Y).Nonempty) (i : ι) : Extends X L (T i) ↔ HasMap X o (T i) :=
  ⟨fun h => (unique_map o sep cover ho i h).exists,
    of_map o (representatives c cover)⟩

end Product

theorem Action.specializes (α : Action X L)
    (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (i : ι) [IsDomain (T i ⊗[K] A)] {F : RingedMap L (Product.source (T i) A)}
    (h : F.Agrees o (Product.intoField (T i) A) (Product.rational X E))
    (p : PrimeSpectrum (T i)) (g : G.Point K) :
    F.pt (Product.over p g) = α.move g ((c i).pt p) := by
  have hh := Product.map_center o (representatives c cover) h (Product.over p g)
  exact sep.unique_center cover (j := (L ((c i).pt p)).val.toRingHom)
    Subtype.val_injective (Product.evaluate (c i) p g hh)
    ⟨(α.stalkEquiv g _).toAlgHom, inferInstance, fun _ => rfl⟩

end
end Char2Atlas
