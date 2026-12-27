import PhaseTwo.UpperFieldWeight
import PhaseTwo.GroundSections
import PhaseTwo.HeightKernelRankField

/-! # Ground weight spaces for a split torus and their scalar extension -/
namespace PhaseTwo.GroundCharacter
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open UpperField HeightField HeightKernel FrobeniusAction GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
variable {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
    {e : R →+* S}
open AddMonoidAlgebra
variable {r : ℕ}

def eig {B : Type} [CommRing B] [Algebra K B] {H : AffineGroup K B}
    (σ : H.Hom G) (X : G.AlgebraAction R) (b : B) :
    Submodule K R where
  carrier := {x | (X.alongHom σ).ρ x = x ⊗ₜ[K] b}
  zero_mem' := by rw [Set.mem_ofPred_eq,map_zero,TensorProduct.zero_tmul]
  add_mem' := by
    intro x y hx hy
    change (X.alongHom σ).ρ (x+y) = _
    rw [map_add,show (X.alongHom σ).ρ x = _ from hx,show (X.alongHom σ).ρ y = _ from hy,
      TensorProduct.add_tmul]
  smul_mem' := by
    intro c x hx
    change (X.alongHom σ).ρ (c • x) = _
    rw [map_smul,show (X.alongHom σ).ρ x = _ from hx,TensorProduct.smul_tmul']

abbrev space (σ : (splitTorus K r).Hom G) (X : G.AlgebraAction R) (b : Lattice r) :
    Submodule K R := eig σ X (single b (1:K))

theorem test (σ : (splitTorus K r).Hom G) (X : G.AlgebraAction R) (b : Lattice r) (x : R) :
    x ∈ space σ X b ↔ ∀ (T : Type) [CommRing T] [Algebra K T] (p : R →ₐ[K] T)
      (t : Fin r → Tˣ),
      X.point p (σ.point ⟨SplitMap.eval K t⟩) x = p x * ((∏ i, t i ^ b i : Tˣ) : T) :=
  weight_test _ _ _ _

theorem extend_space (σ : (splitTorus K r).Hom G)
    {X : G.AlgebraAction R} {Z : (G.extendField L).AlgebraAction S}
    (h : Scalar.Extends K L e) (he : ∀ x, Z.ρ (e x) = h.coactionMap A (X.ρ x))
    (b : Lattice r) (x : S) :
    x ∈ extendSpace h (space σ X b) ↔
    (Z.alongHom (σ.scalarExtension L)).ρ x = x ⊗ₜ[L] (1 ⊗ₜ[K] single b (1:K)) := by
  have hv := HeightKernel.along_scalar h he σ
  constructor
  · intro hx
    let W := eig (σ.scalarExtension L) Z ((1 : L) ⊗ₜ[K] single b (1:K))
    have ht : extendSpace h (space σ X b) ≤ W := by
      apply (extend_le h _ _).mpr
      intro z hz
      change (Z.alongHom (σ.scalarExtension L)).ρ (e z) = _
      have hm : Weight σ X b z := hz
      rw [hv,hm,h.coactionMap_tmul]
    exact ht hx
  intro hx
  rw [mem_extendSpace]
  intro u
  exact eigen_part h hv hx u

end
end PhaseTwo.GroundCharacter
