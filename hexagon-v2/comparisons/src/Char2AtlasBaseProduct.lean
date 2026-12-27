import Char2AtlasAffineCenter
import Char2AtlasBaseAction

/-!
An equivalent regularity test uses just the target chart coordinates.
For Spec R the test follows directly from the coaction on R.
-/
namespace Char2Atlas
open TopologicalSpace
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K R E A ι Y : Type} [Field K] [CommRing R] [Field E] [Algebra K R] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {X : G.AlgebraAction R}
    [TopologicalSpace Y] {L : Y → Subalgebra K E} {B : Subalgebra K E}

theorem Affine.hasCenter {S H : Type} [CommRing S] [Algebra K S] [CommRing H] [IsLocalRing S]
    [IsFractionRing B E] [∀ y, IsLocalRing (L y)] (c : Affine L B)
    (j : S →+* H) (φ : E →+* H) (u : B →ₐ[K] S) (hu : ∀ a, j (u a) = φ a) :
    ∃ y : Y, Center L j φ y :=
  ⟨_, c.center u hu⟩

namespace Product

set_option maxHeartbeats 470000 in
theorem extends_iff [IsDomain (E ⊗[K] A)] [∀ y, IsLocalRing (L y)]
    {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E] (c : ∀ i, Affine L (T i))
    (cover : ∀ y : Y, ∃ i, y ∈ (c i).domain) :
    Extends X L B ↔ ∀ p : PrimeSpectrum (B ⊗[K] A),
      ∃ (i : ι) (u : T i →ₐ[K] Localization.AtPrime p.asIdeal),
        ∀ a, localIn p (u a) = rational X E a := by
  constructor
  · intro h p
    obtain ⟨y, u, _, hu⟩ := h p
    obtain ⟨i, hi⟩ := cover y
    let f := Subalgebra.inclusion ((c i).le_at hi)
    exact ⟨i, u.comp f, fun a => hu (f a)⟩
  · intro h p
    obtain ⟨i, u, hu⟩ := h p
    exact (c i).hasCenter (S := Localization.AtPrime p.asIdeal) (H := FractionRing (E ⊗[K] A))
      (localIn p) (rational X E) u hu

end Product

namespace Base
local notation "tmap" => Algebra.TensorProduct.map

theorem localRings (K R E : Type) [Field K] [CommRing R] [Field E] [Algebra K R] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] :
    ∀ p, IsLocalRing (rings K R E p) := by
  let := fraction K R E
  exact local_of_cover (fun _ : Unit => chart K R E) fun p => ⟨(), cover K R E p⟩

def coaction (X : G.AlgebraAction R) (E : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] :
    coordinates K R E →ₐ[K] (coordinates K R E ⊗[K] A) :=
  (tmap (iso K R E).toAlgHom (AlgHom.id K A)).comp
    (X.ρ.comp (iso K R E).symm.toAlgHom)

theorem coaction_commutes [IsDomain (E ⊗[K] A)] (a : coordinates K R E) :
    Product.chart (coordinates K R E) A (coaction X E a) = Product.rational X E a := by
  obtain ⟨r, rfl⟩ := (iso K R E).surjective a
  rw [iso_apply, Product.rational_base]
  have h : coaction X E (iso K R E r) =
      tmap (iso K R E).toAlgHom (AlgHom.id K A) (X.ρ r) := by
    simp only [coaction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  rw [h]
  change algebraMap _ _ ((tmap (coordinates K R E).val (AlgHom.id K A)).comp
    (tmap (iso K R E).toAlgHom (AlgHom.id K A)) (X.ρ r)) = _
  rw [← Algebra.TensorProduct.map_comp]
  rfl

theorem product (X : G.AlgebraAction R) (E : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] [IsDomain (E ⊗[K] A)] :
    Product.Extends X (rings K R E) (coordinates K R E) := by
  let := fraction K R E
  let := localRings K R E
  apply (Product.extends_iff (fun _ : Unit => chart K R E)
    (fun p => ⟨(), cover K R E p⟩)).mpr
  intro p
  let i := IsScalarTower.toAlgHom K (coordinates K R E ⊗[K] A) (Localization.AtPrime p.asIdeal)
  refine ⟨(), i.comp (coaction X E), fun a => ?_⟩
  exact (Product.localIn_base p (coaction X E a)).trans (coaction_commutes (X := X) a)

end Base
end
end Char2Atlas
