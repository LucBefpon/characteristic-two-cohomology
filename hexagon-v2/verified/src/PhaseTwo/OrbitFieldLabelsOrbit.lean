import PhaseTwo.OrbitFieldLabelsSemilinear

/-! Conjugation of an orbit ideal is the orbit ideal of the conjugate rational point. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K E R S : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra E S]
    {j : R →+* S} (h : Scalar.Extends K E j)
    (σ τ : E ≃ₐ[K] E)
open AffineGroup AffineGroup.AlgebraAction
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {Y : (G.extendField E).AlgebraAction S}
    (hx : FieldTest.Compatible h X Y)
    {p q : S →ₐ[E] E} (hp : ∀ a, q (j a) = σ (p (j a)))

include hx hp

theorem orbit_ground (a : R) :
    Y.orbitAt q (j a) = permute σ (Y.orbitAt p (j a)) := by
  let T := E ⊗[K] A
  have he : Point.extend (permute σ) (G.restrictPoint E T (G.extendField E).generic) =
      G.restrictPoint E T (G.extendField E).generic := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    change permute σ ((1 : E) ⊗ₜ[K] b) = (1 : E) ⊗ₜ[K] b
    rw [permute_tmul,map_one]
  have hc : (permute σ).comp (h.point ((Algebra.ofId E T).comp p)) =
      h.point ((Algebra.ofId E T).comp q) := by
    apply AlgHom.ext
    intro b
    change permute σ (p (j b) ⊗ₜ[K] (1 : A)) = q (j b) ⊗ₜ[K] (1 : A)
    rw [hp,permute_tmul]
  suffices h' : h.point (Y.orbitAt q) = (permute σ).comp (h.point (Y.orbitAt p)) from
    DFunLike.congr_fun h' a
  rw [orbitAt,orbitAt,hx,hx,point_extend,hc,map_inv,map_inv,he]

theorem orbit_coefficient (x : S) :
    Y.orbitAt q (coefficient h σ x) = permute σ (Y.orbitAt p x) := by
  obtain ⟨s,hs⟩ := h.expand x
  rw [← hs]
  simp only [map_sum,coefficient_smul,coefficient_ground,map_smul,permute_smul,
    orbit_ground h σ hx hp]

theorem orbit_translate :
    translate h σ (Orbit.ideal Y p) = Orbit.ideal Y q := by
  ext y
  obtain ⟨x,rfl⟩ := (coefficient h σ).surjective y
  rw [translate_mem]
  change Y.orbitAt p x = 0 ↔ Y.orbitAt q (coefficient h σ x) = 0
  rw [orbit_coefficient h σ hx hp]
  exact ⟨fun he => by rw [he,map_zero],fun he => by
    rw [← symm_permute σ (Y.orbitAt p x),he,map_zero]⟩

end
end PhaseTwo.OrbitFieldLabels
