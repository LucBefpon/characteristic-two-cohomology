import PhaseTwo.UpperFieldFrobenius
import PhaseTwo.UpperFieldPositive
import PhaseTwo.UpperFieldTorus
import CharTwo.Conjugation

/-! # Ground-field torus equations for a contracting subgroup -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {σ : (splitTorus K r).Hom G} {T : (G.extendField L).Torus r}
    (hτ : ∀ t, (σ.scalarExtension L).point (squared K t) = T.τ (t * t))

def groundIdeal (σ : (splitTorus K r).Hom G) (η : Lattice r) : Ideal A :=
  Ideal.span {a | ∃ i, Weight σ G.conjugation i a ∧ 0 ≤ pair i η ∧ G.ε a = 0}

include hτ in
theorem geometric_eigen (i : Lattice r) (x : L ⊗[K] A) :
    x ∈ eig T i ↔
    ((G.extendField L).conjugation.alongHom (σ.scalarExtension L)).ρ x =
      x ⊗ₜ[L] ((1:L) ⊗ₜ[K] AddMonoidAlgebra.single i (1:K)) := by
  let := splitTorus_finiteType K r
  have sep := ((splitTorus K r).extendField L).separating_of_smooth
    (Smooth.extendField (G := splitTorus K r) L (splitTorus_smooth K r))
  rw [eigen_points sep,T.test_eig_iff]
  constructor
  · intro hx g
    obtain ⟨t,rfl⟩ := squared_surjective K g
    have h := hx (t*t)
    rw [hτ,squared_eval,pow_two,conjugation_act]
    rwa [diagonal_apply,character_mul,Units.val_mul] at h
  intro hx t
  obtain ⟨s,rfl⟩ := tuple_squared t
  have h := hx (squared K s)
  rw [diagonal_apply,character_mul,Units.val_mul]
  rwa [hτ,squared_eval,pow_two,conjugation_act] at h

end PhaseTwo.UpperField
