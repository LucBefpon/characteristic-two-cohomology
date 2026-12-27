import PhaseTwo.NormalSplitSeries
import PhaseTwo.GroundCharacterSection

/-! # Comparison of ordinary test-algebra actions with geometric sections -/

noncomputable section
namespace PhaseTwo.NormalSplit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} (hb : Scalar.Extends K L f)
    (hx : ∀ b, Y.ρ (f b) = hb.coactionMap A (X.ρ b))
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)

open HeightField CharTwo.Symbol

theorem original_eval (x : L ⊗[K] B) : (Scalar.Extends.original K L B).equiv x = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy]
  | tmul c b => rw [Scalar.Extends.equiv_tmul,← Scalar.smul_one]; rfl

theorem onTest_original {Y : (G.extendField L).AlgebraAction (L ⊗[K] B)}
    (he : ∀ b, Y.ρ (Scalar.incl K L B b) =
      (Scalar.Extends.original K L B).coactionMap A (X.ρ b))
    (g : (G.extendField L).Point L) (x : L ⊗[K] B) :
    X.rep.onTest L (G.restrictPoint L L g) x = Y.act g x := by
  have h := GroundFiltration.onTest_scalar (Scalar.Extends.original K L B) he g x
  rwa [original_eval,original_eval] at h

theorem base_act (X : G.AlgebraAction B) (g : (G.extendField L).Point L) (x : L ⊗[K] B) :
    (action L X).act g x = X.rep.onTest L (G.restrictPoint L L g) x :=
  (onTest_original (action_scalar L X) g x).symm

theorem stable (X : G.AlgebraAction B) {Q : Submodule K B} (h : X.rep.CoeffStable Q)
    (g : (G.extendField L).Point L) {x : L ⊗[K] B} (hx : x ∈ Q.baseChange L) :
    (action L X).act g x ∈ Q.baseChange L := by
  obtain ⟨V,hV⟩ := X.rep.induce Q.subtype Q.subtype_injective fun u x => by
    rw [Submodule.range_subtype]
    exact h u _ x.property
  obtain ⟨y,rfl⟩ := hx
  rw [base_act,(Representation.intertwines_test _ _ _).mp hV]
  exact LinearMap.mem_range_self _ _

variable [Infinite L]

theorem sections_act {a : F.P} {V : G.Representation (induced d a)}
    (hv : V.TestMap G.leftRegular.rep (induced d a).subtype)
    (g : (G.extendField L).Point L) (x : L ⊗[K] induced d a) :
    sections d a (V.onTest L (G.restrictPoint L L g) x) =
      inducedAct d.weights a g (sections d a x) := by
  apply Subtype.ext
  funext t
  let J := G.extendField L
  let p := (induced d a).subtype.baseChange L
  change J.regular (p _) t = J.regular (p x) (g⁻¹*t)
  unfold p
  rw [← hv,onTest_original (GroundCharacter.left_scalar (G := G) (L := L)),
    ← AlgebraAction.act_rep,J.leftRegular_points,J.regular_left]

end PhaseTwo.NormalSplit
