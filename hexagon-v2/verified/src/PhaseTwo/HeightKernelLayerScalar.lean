import PhaseTwo.HeightKernelPieceScalar
import PhaseTwo.HeightKernelRings

/-! # Field extension and Frobenius-semilinear comparison of the two kernel layers -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightField
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {L : AffineGroup K A} {G : AffineGroup K B}
    {X : G.AlgebraAction C} {Y : L.AlgebraAction D} {ι : L.Hom G}
    {F : L.Flag} {d : F.Data}
open CharTwo.AstraSprint.Levi
open scoped TensorProduct
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redL : L.Reductive) (ι : L.Hom G)
    {E : Type} [Field E] [Algebra K E] [CharP E 2]

open scoped TensorProduct
variable {R : Type} [CommRing R] [Algebra E R] {j : C →+* R}
    (h : Scalar.Extends K E j) {S T : Submodule K C} {U V : Submodule E R}
    (hs : extendSpace h S = U) (ht : extendSpace h T = V)

omit [CharP K 2] in
include hs ht in
theorem piece_scalar_twist (i : S ≤ T) :
    ∃ e : Piece (Untwist.sub U) (Untwist.sub V) ≃+ E ⊗[K] (Piece S T),
      (∀ (c : E) x, e (c • x) = c^2 • e x) ∧
      ∀ y : E, ∀ x : T, ∀ w : Untwist.sub V, w.val.val = y • j x.val →
        e (project _ _ w) = y ⊗ₜ[K] project S T x := by
  obtain ⟨l,hl⟩ := piece_scalar h hs ht i
  obtain ⟨p,hp,hc⟩ := piece_untwist U V
  refine ⟨p.trans l.symm.toAddEquiv,?_,?_⟩
  · intro c x
    change l.symm (p (c • x)) = c^2 • l.symm (p x)
    rw [hc,map_smul]
  intro y x w hw
  change l.symm (p (project _ _ w)) = _
  apply l.injective
  rw [LinearEquiv.apply_symm_apply,hp,hl]
  exact congrArg (project U V) (Subtype.ext (hw.trans (restrictSpace_tmul h T V ht y x).symm))

abbrev extLayer (m : ℤ) := Piece (extStage redL ι (m-1)) (extStage redL ι m)

theorem ext_layer_scalar (E : Type) [Field E] [Algebra K E] [CharP E 2] (m : ℤ) :
    ∃ e : E ⊗[K] (extLayer redL ι m) ≃ₗ[E]
      extLayer (redL.extendField E) (ι.scalarExtension E) m, ∀ c : E, ∀ x : extStage redL ι m,
        e (c ⊗ₜ[K] project (extStage redL ι (m-1)) _ x) =
          project (extStage (redL.extendField E) (ι.scalarExtension E) (m-1)) _
            (extEquiv redL ι E m (c ⊗ₜ[K] x)) :=
  piece_scalar (G.scalarExt_extends E) (ext_scalar redL ι E (m-1)) (ext_scalar redL ι E m)
    (stage_mono redL (G.extAction.alongHom ι) ι.pullExt (show m - 1 ≤ m by omega))

theorem ext_layer_untwist (E : Type) [Field E] [Algebra K E] [CharP E 2] (m : ℤ) :
    ∃ e : Piece
      (Untwist.sub (extendSpace (G.scalarExt_extends E) (extStage redL ι (m-1))))
      (Untwist.sub (extendSpace (G.scalarExt_extends E) (extStage redL ι m))) ≃+
        E ⊗[K] (extLayer redL ι m),
      (∀ (c : E) x, e (c • x) = c^2 • e x) ∧
      ∀ y : E, ∀ x : extStage redL ι m,
        ∀ w : Untwist.sub (extendSpace (G.scalarExt_extends E) (extStage redL ι m)),
          w.val.val = y • G.scalarExt E x.val →
            e (project _ _ w) = y ⊗ₜ[K] project (extStage redL ι (m-1)) _ x :=
  piece_scalar_twist (G.scalarExt_extends E) (S := extStage redL ι (m-1)) (T := extStage redL ι m) rfl rfl
    (stage_mono redL (G.extAction.alongHom ι) ι.pullExt (show m - 1 ≤ m by omega))

abbrev tateLayer (m : ℤ) := Piece (tateStage redL ι (m-1)) (tateStage redL ι m)

omit [Algebra.FiniteType K B] in
theorem tate_layer_scalar (E : Type) [Field E] [Algebra K E] [CharP E 2] (m : ℤ) :
    ∃ e : E ⊗[K] (tateLayer redL ι m) ≃ₗ[E]
      tateLayer (redL.extendField E) (ι.scalarExtension E) m, ∀ c : E, ∀ x : tateStage redL ι m,
        e (c ⊗ₜ[K] project (tateStage redL ι (m-1)) _ x) =
          project (tateStage (redL.extendField E) (ι.scalarExtension E) (m-1)) _
            (tateEquiv redL ι E m (c ⊗ₜ[K] x)) :=
  piece_scalar (G.scalarT_extends E) (tate_scalar redL ι E (m-1)) (tate_scalar redL ι E m)
    (stage_mono redL (G.tateAction.alongHom ι) ι.pullT (show m - 1 ≤ m by omega))

omit [Algebra.FiniteType K B] in
theorem tate_layer_untwist (E : Type) [Field E] [Algebra K E] [CharP E 2] (m : ℤ) :
    ∃ e : Piece
      (Untwist.sub (extendSpace (G.scalarT_extends E) (tateStage redL ι (m-1))))
      (Untwist.sub (extendSpace (G.scalarT_extends E) (tateStage redL ι m))) ≃+
        E ⊗[K] (tateLayer redL ι m),
      (∀ (c : E) x, e (c • x) = c^2 • e x) ∧
      ∀ y : E, ∀ x : tateStage redL ι m,
        ∀ w : Untwist.sub (extendSpace (G.scalarT_extends E) (tateStage redL ι m)),
          w.val.val = y • G.scalarT E x.val →
            e (project _ _ w) = y ⊗ₜ[K] project (tateStage redL ι (m-1)) _ x :=
  piece_scalar_twist (G.scalarT_extends E) (S := tateStage redL ι (m-1)) (T := tateStage redL ι m) rfl rfl
    (stage_mono redL (G.tateAction.alongHom ι) ι.pullT (show m - 1 ≤ m by omega))



end
end PhaseTwo.HeightKernel
