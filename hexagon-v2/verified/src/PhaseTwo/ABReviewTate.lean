import PhaseTwo.ABReviewTail
import PhaseTwo.ABReviewUnique

/-! # Automatic grading and strictness for equivariant maps on Tate algebras -/

namespace PhaseTwo.ABReview
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open CharTwo.Extension.ConstantRees CharTwo.Symbol
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CharP K 2]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {L : AffineGroup K A} {G : AffineGroup K B} {ι : L.Hom G}


/-- The Tate grading singled out by the canonical splitting. -/
def tatePiece (redG : G.Reductive) (q : ℕ) : Submodule K G.T :=
  (G.FirstExtq q).map (splitting redG).toLinearMap

def TateGraded (redL : L.Reductive) (redG : G.Reductive) (f : G.T →ₐ[K] L.T) : Prop :=
  ∀ q, ∀ a ∈ tatePiece redG q, f a ∈ tatePiece redL q

/-- Strictness without a surjectivity assumption. -/
def Strict (f : G.T →ₐ[K] L.T) : Prop :=
  (∀ q, ∀ x ∈ G.F q, f x ∈ L.F q) ∧
  ∀ q, ∀ x : G.T, f x ∈ L.F q → ∃ y ∈ G.F q, f y = f x

def tateSymbol (redL : L.Reductive) (redG : G.Reductive) (f : G.T →ₐ[K] L.T) :
    G.FirstExt →ₐ[K] L.FirstExt :=
  residue redL (f.comp (splitting redG).toAlgHom)

theorem tateSymbol_apply (redL : L.Reductive) (redG : G.Reductive) (f : G.T →ₐ[K] L.T)
    (x : G.FirstExt) :
    splitting redL (tateSymbol redL redG f x) = f (splitting redG x) :=
  (splitting redL).apply_symm_apply _

theorem tateSymbol_over (redL : L.Reductive) (redG : G.Reductive)
    {f : G.T →ₐ[K] L.T} (he : L.tateAction.Over G.tateAction ι f) :
    L.extAction.Over G.extAction ι (tateSymbol redL redG f) := by
  apply residue_over redL
  apply AlgebraAction.over_action.mpr
  intro u x
  exact (AlgebraAction.over_action.mp he u (splitting redG x)).trans (congrArg f
    (AlgebraAction.equivariant_action.mp (splitting_spec redG).equivariant.forward (ι.dual u) x))

theorem tate_of_graded (redL : L.Reductive) (redG : G.Reductive)
    {f : G.T →ₐ[K] L.T} (h : Graded (tateSymbol redL redG f)) :
    TateGraded redL redG f ∧ Strict f := by
  have hL := (splitting_spec redL).mem_F_iff
  have hG := (splitting_spec redG).mem_F_iff
  refine ⟨?_,?_,?_⟩
  · rintro q _ ⟨x,hx,rfl⟩
    exact ⟨_,h q x hx,tateSymbol_apply redL redG f x⟩
  · intro q y hy
    obtain ⟨x,rfl⟩ := (splitting redG).surjective y
    rw [← tateSymbol_apply redL redG f,hL]
    exact h.filtered ((hG q x).mp hy)
  intro q y hy
  obtain ⟨x,rfl⟩ := (splitting redG).surjective y
  rw [← tateSymbol_apply redL redG f,hL] at hy
  obtain ⟨z,hz,e⟩ := h.strict x hy
  refine ⟨splitting redG z,(hG q z).mpr hz,?_⟩
  rw [← tateSymbol_apply redL redG f, e, tateSymbol_apply]

theorem tate_strict (redL : L.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    {f : G.T →ₐ[K] L.T} (he : L.tateAction.Over G.tateAction ι f) :
    TateGraded redL redG f ∧ Strict f :=
  tate_of_graded redL redG (graded_of_over redL redG hι (tateSymbol_over redL redG he))

theorem tate_equivariant (redG : G.Reductive) {f : G.T →ₐ[K] G.T}
    (he : G.tateAction.Equivariant G.tateAction f) : TateGraded redG redG f ∧ Strict f :=
  tate_strict redG redG (self_levi redG) he


end
end PhaseTwo.ABReview
