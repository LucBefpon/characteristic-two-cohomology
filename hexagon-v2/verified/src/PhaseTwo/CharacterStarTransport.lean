import PhaseTwo.CharacterStarSeries

/-! # Transport of complete character series and their supports -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct Classical
open IsotypicStar FrobeniusAction HeightField HeightKernel
set_option autoImplicit false
set_option maxHeartbeats 780000
open GroundCharacter GroundFiltration
open CharTwo.AstraSprint.Levi (IsLevi)
variable {P Q : Type} [AddCommGroup P] [Module ℤ P] [AddCommGroup Q] [Module ℤ Q]

structure Transports (u : P ≃ₗ[ℤ] Q) (c : ℕ → AddMonoidAlgebra ℤ P)
    (b : ℕ → AddMonoidAlgebra ℤ Q) : Prop where
  degree : ∀ q, reindex u (c q) = b q

namespace Transports
variable {u : P ≃ₗ[ℤ] Q} {c : ℕ → AddMonoidAlgebra ℤ P} {b : ℕ → AddMonoidAlgebra ℤ Q}
    (h : Transports u c b)
include h

theorem series : mapSeries u (full c) = full b := series_eq u h.degree

theorem coeff (q : ℕ) (a : P) : (b q).coeff (u a) = (c q).coeff a := by
  rw [← h.degree q,reindex_coeff]

theorem support (q : ℕ) (a : P) :
    u a ∈ (b q).coeff.support ↔ a ∈ (c q).coeff.support := by
  rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,h.coeff]

theorem presentation {s : Formal.Series (AddMonoidAlgebra ℤ P)}
    {t : Formal.Series (AddMonoidAlgebra ℤ Q)} (hs : full c = s) (ht : full b = t) :
    mapSeries u s = t := by rw [← hs,← ht,h.series]

theorem congr {c' : ℕ → AddMonoidAlgebra ℤ P} {b' : ℕ → AddMonoidAlgebra ℤ Q}
    (hc : ∀ q, c' q = c q) (hb : ∀ q, b' q = b q) : Transports u c' b' := by
  rwa [funext hc,funext hb]

end Transports
end
end PhaseTwo.CharacterStar
