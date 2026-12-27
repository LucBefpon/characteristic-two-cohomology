import PhaseTwo.HeightCartanForm

/-! # A common Cartan algebra for the scalar extensions of the three ground graded rings -/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
  {F : (G.extendField L).Flag} (red : G.Reductive) (d : F.Data)

def Carries {R S D : Type} [CommRing R] [CommRing S] [CommRing D]
    [Algebra K R] [Algebra K S] [Algebra L D]
    (f : R ≃ₐ[K] S)
    (e : Untwist L (L ⊗[K] R) ≃ₐ[L] D) (g : Untwist L (L ⊗[K] S) ≃ₐ[L] D) : Prop :=
  ∀ z : L ⊗[K] R, g (Untwist.of L _
    (Algebra.TensorProduct.map (AlgHom.id L L) f.toAlgHom z)) = e (Untwist.of L _ z)

theorem splitForm_compat (u : Triple (red.extendField L) d) :
    Carries (splitGr red) (extForm red d u).equiv (tateForm red d u).equiv := by
  intro z
  have he := tensor_square (H_base red L).extends_theta
    (T_base red L).extends_theta (splitGr red) (splitGr (red.extendField L))
    (splitGr_scalar red L) z
  exact (tateForm_eval red d u _).trans ((congrArg u.tate.equiv
    (congrArg (Untwist.of L _) he)).trans
    ((u.viaSplitting (Untwist.of L _ ((H_base red L).extends_theta.equiv z))).trans
      (extForm_eval red d u z).symm))

theorem barForm_compat (u : Triple (red.extendField L) d) :
    Carries (barGr red) (barForm red d u).equiv (extForm red d u).equiv := by
  intro z
  have he := tensor_square (BarH_base red L).extends_theta
    (H_base red L).extends_theta (barGr red) (barGr (red.extendField L))
    (barGr_scalar red L) z
  exact (extForm_eval red d u _).trans ((congrArg u.ext.equiv
    (congrArg (Untwist.of L _) he)).trans
    ((u.viaBar (Untwist.of L _ ((BarH_base red L).extends_theta.equiv z))).trans
      (barForm_eval red d u z).symm))

theorem forms_exists :
    ∃ (e : extModel red d) (t : tateModel red d) (b : barModel red d),
      t.action = e.action ∧ b.action = e.action ∧
      Carries (splitGr red) e.equiv t.equiv ∧ Carries (barGr red) b.equiv e.equiv := by
  obtain ⟨u⟩ := triple_exists (red.extendField L) d
  exact ⟨extForm red d u,tateForm red d u,barForm red d u,u.sameTate,u.sameBar,
    splitForm_compat red d u,barForm_compat red d u⟩

end
end PhaseTwo.CohomologyHeight
