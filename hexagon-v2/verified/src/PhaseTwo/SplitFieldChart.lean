import PhaseTwo.SplitFieldLaurent
import PhaseTwo.SplitFieldMorphism
import PhaseTwo.UpperFieldRecognitionTwist

/-! # A geometric torus chart represented by a split group over the ground field -/
namespace PhaseTwo.SplitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice PhaseTwo.SeparablePoint
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
open UpperField
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
variable {G : AffineGroup K A}

def Marked (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] : Prop :=
  ∃ (F : (G.extendField L).Flag) (σ : (splitTorus K F.rank).Hom G),
    ∀ t, (σ.scalarExtension L).point (parameter K t) = F.T.τ t

variable [CharP L 2] [IsAlgClosed L]

theorem chart_of_realized {P : (G.extendField L).Flag} (hr : ∀ a, Realized K P a) :
    ∃ σ : (splitTorus K P.rank).Hom G,
      ∀ t, (σ.scalarExtension L).point (parameter K t) = P.T.τ t := by
  let T := splitTorus K P.rank
  let := splitTorus_finiteType K P.rank
  have hd := (T.extendField L).separating_of_smooth (Smooth.extendField (G := T) L
    (splitTorus_smooth K P.rank))
  let e : T.Point L ≃* TorusPoints L P.rank := (torusCoordinates K P.rank).points L
  let f := (G.restrictPoint L L).toMonoidHom.comp (P.T.τ.comp e.toMonoidHom)
  have hf (x : T.Point L) : f x = G.restrictPoint L L (P.T.τ (e x)) := rfl
  have h (a : A) : ∃ q, ∀ x : T.Point L, x.eval q = (f x).eval a := by
    obtain ⟨p,hp⟩ := hr a
    refine ⟨p,fun x => ?_⟩
    rw [hf,G.restrictPoint_eval,← hp]
    exact DFunLike.congr_fun (SplitMap.eval_tuple x.eval).symm _
  obtain ⟨σ,hσ⟩ := morphism hd f h
  refine ⟨σ,fun t => ?_⟩
  apply (G.restrictPoint L L).injective
  rw [σ.scalarExtension_point L,parameter,MulEquiv.apply_symm_apply,hσ,hf]
  exact congrArg (fun v => G.restrictPoint L L (P.T.τ v)) (SplitMap.tuple_eval t)

theorem Marked.split (h : Marked G L) :
    ∃ (r : ℕ) (σ : (splitTorus K r).Hom G), SplitMaximal L σ := by
  obtain ⟨F,σ,hσ⟩ := h
  exact ⟨F.rank,σ,of_geometric_chart F.maximal hσ⟩

variable [CharP K 2] [Algebra.FiniteType K A]
theorem Marked.matches_chart (h : Marked G L) (red : G.Reductive) :
    ∃ (F : (G.extendField L).Flag) (_d : F.Data)
      (σ : (splitTorus K F.rank).Hom G.frobeniusTwist), Matches F σ ∧ SplitMaximal L σ := by
  obtain ⟨F,σ,hσ⟩ := h
  obtain ⟨d⟩ := F.data_exists (red.extendField L)
  have ht := matches_twist hσ
  exact ⟨F,d,twistChart σ,ht,ht.maximal red⟩

end
end PhaseTwo.SplitField
