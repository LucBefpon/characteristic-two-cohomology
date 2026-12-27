import PhaseTwo.IsotypicLayer
import PhaseTwo.GaloisLayerFull
import PhaseTwo.GroundFiltrationRefined

/-! # Simultaneous ground-field filtrations through every degree and height -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
open HeightKernel HeightField FrobeniusAction
variable {K E A B C D : Type} [Field K] [Field E] [Algebra K E] [CharP K 2] [CharP E 2]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing D] [Algebra E D] {G : AffineGroup K A} {H : AffineGroup K B}
    {f : C →+* D}
variable [Algebra.FiniteType K B] (redH : H.Reductive)
    {U : H.frobeniusTwist.AlgebraAction C} {V : (H.extendField E).frobeniusTwist.AlgebraAction D}
    {P Q : Submodule K C} {P' Q' : Submodule E D} (h : Scalar.Extends K E f)
    (he : ∀ x, V.ρ (f x) = FrobeniusAction.change (G := H) redH.smooth h (U.ρ x))
    (hp : extendSpace h P = P') (hq : extendSpace h Q = Q')
open GroundFiltration GaloisLayer
variable {L : Type} [Field L] [CharP L 2] [Algebra E L] [IsAlgClosed L]
    {F : ((H.extendField E).extendField L).Flag} {d : F.Data}
    {σ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F σ) {m : ℤ} {c : F.P → ℕ}

/-- A filtration of T and one of each degree, with all their step quotients
identified label by label after extension to E. -/
def Filtered (redH : H.Reductive) (d : F.Data) (h : Scalar.Extends K E f)
    (U : H.frobeniusTwist.AlgebraAction C) (V : (H.extendField E).frobeniusTwist.AlgebraAction D)
    (T : Submodule K C) (S : ℕ → Submodule K C) (R : ℕ → ℤ → Submodule K C)
    (R' : ℕ → ℤ → Submodule E D) (n : ℕ → F.P → ℕ) : Prop :=
  (∀ q m, extendSpace h (R q m) = R' q m) ∧
    ∃ a : Layers U.rep R, GaloisLayer.Full a T S ∧
      ∀ q m, Layer redH d f (a q m) V (R' q (m-1)) (R' q m) m
        (fun μ => if d.height μ = m then n q μ else 0)

variable [FiniteDimensional K E] [IsGalois K E]
    {T : Submodule K C} {S : ℕ → Submodule K C} {R : ℕ → ℤ → Submodule K C}
    {S' : ℕ → Submodule E D} {R' : ℕ → ℤ → Submodule E D} {n : ℕ → F.P → ℕ}

include he hs in
theorem filtered (b : GaloisLayer.Basis T S R) (stable : ∀ q m, U.rep.CoeffStable (R q m))
    (base : ∀ q m, extendSpace h (R q m) = R' q m)
    (split : ∀ q, Refined d V.rep (S' q) (R' q) (n q)) :
    Filtered redH d h U V T S R R' n := by
  have step (q : ℕ) (m : ℤ) : ∃ a : Decomposition U.rep (R q (m-1)) (R q m),
      Layer redH d f a V (R' q (m-1)) (R' q m) m
        (fun μ => if d.height μ = m then n q μ else 0) := by
    have := b.finite q
    have : Module.Finite K (R q m) := Module.Finite.of_injective
      (Submodule.inclusion (b.le q m)) (Submodule.inclusion_injective _)
    exact layer redH h he (base q (m-1)) (base q m) hs (b.mono q (by omega))
      (stable q (m-1)) (stable q m) ((split q).split m)
  choose a ha using step
  exact ⟨base,a,GaloisLayer.full b a,ha⟩
end
end PhaseTwo.Isotypic
