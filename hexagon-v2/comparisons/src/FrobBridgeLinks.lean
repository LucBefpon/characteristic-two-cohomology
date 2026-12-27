import FrobBridgeAttachment
import QuotAtlasMatched

/-! A matched pair of marked opens and an ambient change of coordinates.
The square uses the actual locally ringed maps, over any four choices of
fraction fields. -/
namespace FrobBridge
open CategoryTheory PrimeSpectrum Char2Atlas QuotAtlas Space
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 140000

variable {K A R S M N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing M] [Algebra K M]
    [CommRing N] [Algebra K N]

section Maps
variable (E Q D : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E]
    [IsFractionRing R E] [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q]
    [IsFractionRing S Q] [Field D] [Algebra K D] [Algebra M D] [IsScalarTower K M D]
    [IsFractionRing M D]

def affineIso (u : R ≃ₐ[K] S) : spectrum K S Q ≅ spectrum K R E :=
  (wholeIso K S Q).symm ≪≫ coordinateIso E Q u
    (Set.ext fun _ => ⟨fun _ => full_mem _,fun _ => full_mem _⟩) ≪≫ wholeIso K R E

theorem affineIso_hom (u : R ≃ₐ[K] S) :
    (affineIso E Q u).hom = spectrumMap E Q u.toAlgHom := rfl

theorem toAmbient_comp (p : R →ₐ[K] S) (q : S →ₐ[K] M) (W : Set M) :
    toAmbient Q D q W ≫ spectrumMap E Q p = toAmbient E D (q.comp p) W := by
  rw [←open_square,Category.assoc,spectrumMap_comp,open_square]

end Maps

variable [Algebra.FiniteType K A] {G : AffineGroup K A} {red : G.Reductive}
    {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R} {Y : G.AlgebraAction S}
    {L : G.AlgebraAction M} {I : G.AlgebraAction N}
    {C : R →+ R} {B : S →+ S} {V : M →+ M} {W : N →+ N}
    {j : M →ₐ[K] A} {k : N →ₐ[K] A} {e : M ≃ₐ[K] N}

def Linked (p : R →ₐ[K] M) (q : S →ₐ[K] N) (u : R ≃ₐ[K] S)
    (hm : Matched L I j k e) (b : Base.Splits d X C) (c : Base.Splits d Y B)
    (l : SourceAndTargets red d L j V (orbits L))
    (i : SourceAndTargets red d I k W (orbits I)) : Prop :=
  ∀ (E Q D T : Type)
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q]
    [Field D] [Algebra K D] [Algebra M D] [IsScalarTower K M D] [IsFractionRing M D]
    [Field T] [Algebra K T] [Algebra N T] [IsScalarTower K N T] [IsFractionRing N T],
    let a := affineIso E Q u
    let v := coordinateIso D T e hm.2.2.1
    Along a.hom (baseEquiv K S Q (onSpec c Q)) (baseEquiv K R E (onSpec b E)) ∧
    Along v.hom (sourceEquiv (onSource i T)) (sourceEquiv (onSource l D)) ∧
    v.hom ≫ toAmbient E D p (charts j) = toAmbient Q T q (charts k) ≫ a.hom

theorem link [IsDomain R] {p : R →ₐ[K] M} {q : S →ₐ[K] N} {u : R ≃ₐ[K] S}
    (hm : Matched L I j k e) (sq : e.toAlgHom.comp p = q.comp u.toAlgHom)
    (h₁ : ∀ a, B (u a) = u (C a)) (h₂ : ∀ a, W (e a) = e (V a))
    (b : Base.Splits d X C) (c : Base.Splits d Y B)
    (l : SourceAndTargets red d L j V (orbits L))
    (i : SourceAndTargets red d I k W (orbits I)) : Linked p q u hm b c l i := by
  intro E Q D T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  let := l.choose
  let := Base.localRings K R E
  let := Base.localRings K S Q
  obtain ⟨_,he,_,hs⟩ := onSpec_spec b E
  obtain ⟨_,he',_,hs'⟩ := onSpec_spec c Q
  refine ⟨spectrumMap_along hs.values he u.toAlgHom h₁ hs'.values he',
    iso_along D T e hm.2.2.1 h₂ (onSource_coords l D) (onSource_coords i T),?_⟩
  exact (ambient_square E D T p e.toAlgHom (forward e hm.2.2.1)).trans
    ((congrArg (fun z => toAmbient E T z (charts k)) sq).trans
      (toAmbient_comp E Q T u.toAlgHom q (charts k)).symm)

#print axioms affineIso_hom
#print axioms toAmbient_comp
#print axioms link

end
end FrobBridge
