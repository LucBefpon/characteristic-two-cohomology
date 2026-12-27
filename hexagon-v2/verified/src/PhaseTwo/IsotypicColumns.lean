import PhaseTwo.GaloisBlockSystem

/-! # Central projectors onto entire families of equal summands -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
variable {E B N I : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup N] [Module E N]
    {J : AffineGroup E B} {W : J.Representation N}

/-- Projectors separating the labels in a given representation.
Each projector is central among equivariant endomorphisms, and each
central equivariant endomorphism acts as a scalar on every projector. -/
structure Columns (W : J.Representation N) (I : Type) where
  p : I → Module.End E N
  idem : ∀ i, (p i).comp (p i) = p i
  orth : ∀ {i j}, i ≠ j → (p i).comp (p j) = 0
  nonzero : ∀ i, p i ≠ 0
  separate : ∀ {x y}, (∀ i, p i x = p i y) → x = y
  rational : ∀ i, W.Intertwines W (p i)
  central : ∀ i T, W.Intertwines W T → Commute (p i) T
  scalar : ∀ T, W.Intertwines W T → (∀ U, W.Intertwines W U → Commute T U) →
    ∀ i, ∃ c : E, (p i).comp T = c • p i

/-- Coordinates arranged in rows of equal summands.
The coefficient action is identical on all copies of one label. -/
structure Rows (W : J.Representation N) (I : Type) (U : I → Type)
    [∀ i, AddCommGroup (U i)] [∀ i, Module E (U i)] (n : I → ℕ) where
  positive : ∀ i, 0 < n i
  nontrivial : ∀ i, Nontrivial (U i)
  act : ∀ i, J.Representation (U i)
  e : N ≃ₗ[E] ((i : I) → Fin (n i) → U i)
  equivariant : ∀ u x i k, e (W.action u x) i k = (act i).action u (e x i k)
  orth : ∀ i j, i ≠ j → ∀ T : U i →ₗ[E] U j, (act i).Intertwines (act j) T → T = 0
  scalar : ∀ i (T : Module.End E (U i)), (act i).Intertwines (act i) T →
    ∃ c : E, T = c • LinearMap.id
end
end PhaseTwo.Isotypic
