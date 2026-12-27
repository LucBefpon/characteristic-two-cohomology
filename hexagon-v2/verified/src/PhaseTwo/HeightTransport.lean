import CharTwo.ScalarLocalTensor
import CharTwo.BarScalarRational
import CharTwo.GeoTransport
import CharTwo.VertexSchemeBase

/-!
# Coefficient transport for the height filtration

The fixed L-algebra structure on T need not equal the second map g.
The comparison with the original K-algebra is made via h.
-/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {T : Type} [CommRing T] [Algebra L T] [Algebra K T] [IsScalarTower K L T]
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
  {e : R →+* S} (h : Scalar.Extends K L e)

def transport (g : L →ₐ[K] T) : S →+* T ⊗[L] S :=
  let : Algebra K S := Algebra.compHom S (algebraMap K L)
  let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : R →ₐ[K] S := ⟨e,h.scalar⟩
  (Scalar.tmap L g f).toRingHom.comp h.equiv.symm.toRingHom

theorem transport_ground (g : L →ₐ[K] T) (c : L) (x : R) :
    transport h g (c • e x) = g c ⊗ₜ[L] e x := by
  rw [← h.equiv_tmul]
  let : Algebra K S := Algebra.compHom S (algebraMap K L)
  let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : R →ₐ[K] S := ⟨e,h.scalar⟩
  change Scalar.tmap L g f (h.equiv.symm _) = _
  rw [AlgEquiv.symm_apply_apply,Scalar.tmap_tmul]
  rfl

theorem transport_algebraMap (g : L →ₐ[K] T) (c : L) :
    transport h g (algebraMap L S c) = g c ⊗ₜ[L] (1 : S) := by
  simpa only [map_one,Algebra.smul_def,mul_one] using transport_ground h g c 1

theorem transport_smul (g : L →ₐ[K] T) (c : L) (x : S) :
    transport h g (c • x) = g c • transport h g x := by
  rw [Algebra.smul_def,map_mul,transport_algebraMap,Algebra.smul_def]
  rfl

variable {B C D : Type} [CommRing B] [Algebra L B] [CommRing C] [Algebra L C] [CommRing D]

def pairMap (r : L →+* D) (a : B →+* D) (b : C →+* D)
    (ha : ∀ c, a (algebraMap L B c) = r c) (hb : ∀ c, b (algebraMap L C c) = r c) :
    B ⊗[L] C →+* D :=
  let : Algebra L D := r.toAlgebra
  (productMap (⟨a,ha⟩ : B →ₐ[L] D) (⟨b,hb⟩ : C →ₐ[L] D)).toRingHom

theorem pairMap_tmul (r : L →+* D) (a : B →+* D) (b : C →+* D)
    (ha : ∀ c, a (algebraMap L B c) = r c) (hb : ∀ c, b (algebraMap L C c) = r c)
    (x : B) (y : C) : pairMap r a b ha hb (x ⊗ₜ[L] y) = a x * b y := by
  let : Algebra L D := r.toAlgebra
  exact productMap_apply_tmul (⟨a,ha⟩ : B →ₐ[L] D) (⟨b,hb⟩ : C →ₐ[L] D) x y

end
end PhaseTwo.HeightField
