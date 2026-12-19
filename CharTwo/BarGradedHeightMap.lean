import CharTwo.BarGradedHeight
import CharTwo.RationalHeight

/-!
# Transporting the direct sum of height quotients along a rational isomorphism
-/

noncomputable section

namespace CharTwo.AffineGroup.RationalIso

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {e : B ≃ₐ[K] C}
    {F : G.Flag} [Infinite K] (h : RationalIso X Y e) (d : F.Data)

def directHeights : d.HeightSum X ≃ₐ[K] d.HeightSum Y :=
  (d.heightFiltration X).stepSumEquiv.trans
    ((h.heights d).trans (d.heightFiltration Y).stepSumEquiv.symm)

theorem directHeights_apply (z : d.HeightSum X) :
    (d.heightFiltration Y).stepSumEquiv (h.directHeights d z) =
      h.heights d ((d.heightFiltration X).stepSumEquiv z) :=
  (d.heightFiltration Y).stepSumEquiv.apply_symm_apply _

theorem directHeights_term (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m) :
    h.directHeights d (d.heightTerm X m x hx) =
      d.heightTerm Y m (e x) ((h.level d m x).mpr hx) := by
  apply (d.heightFiltration Y).stepSumEquiv.injective
  rw [h.directHeights_apply]
  unfold Flag.Data.heightTerm
  erw [Increasing.stepSumEquiv_term, Increasing.stepSumEquiv_term]
  exact h.heights_leading d m x hx

theorem directHeights_grade (m : ℤ) (z : d.HeightSum X) :
    h.directHeights d z ∈ (d.heightFiltration Y).stepSummand m ↔
      z ∈ (d.heightFiltration X).stepSummand m := by
  unfold Increasing.stepSummand
  rw [← Increasing.stepSumEquiv_grade, h.directHeights_apply, h.heights_grade,
    Increasing.stepSumEquiv_grade]

theorem directHeights_piece {P : Submodule K B} {Q : Submodule K C}
    (eq : ∀ x, e x ∈ Q ↔ x ∈ P) (z : d.HeightSum X) :
    h.directHeights d z ∈ (d.heightFiltration Y).stepPart Q ↔
      z ∈ (d.heightFiltration X).stepPart P := by
  rw [d.heightSum_piece,d.heightSum_piece,h.directHeights_apply,h.heights_piece d eq]

theorem directHeights_equivariant {U : G.AlgebraAction (d.HeightSum X)}
    {V : G.AlgebraAction (d.HeightSum Y)}
    (hU : (d.heightFiltration X).StepInduced X U)
    (hV : (d.heightFiltration Y).StepInduced Y V) :
    RationalIso U V (h.directHeights d) := by
  apply rationalIso_of_equivariant
  apply AlgebraAction.equivariant_action.mpr
  intro u z
  change V.rep.action u (h.directHeights d z) = h.directHeights d (U.rep.action u z)
  induction z using (d.heightFiltration X).stepSum_induction with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | hom m x =>
    obtain ⟨hu,he⟩ := hU m x u
    obtain ⟨hv,hf⟩ := hV m ⟨e x.val,(h.level d m _).mpr x.property⟩ u
    rw [he]
    change V.rep.action u (h.directHeights d (d.heightTerm X m x.val x.property)) =
      h.directHeights d (d.heightTerm X m _ hu)
    erw [h.directHeights_term,h.directHeights_term]
    exact hf.trans (congrArg ((d.heightFiltration Y).stepTerm m)
      (Subtype.ext (AlgebraAction.Equivariant.on_rep h.forward u x.val)))

theorem directHeights_comp (f : d.HeightIso Y) (z : d.HeightSum X) :
    (h.heightIso d f).direct z = f.direct (h.directHeights d z) := by
  apply d.sectionEquiv.injective
  rw [Flag.Data.HeightIso.direct_apply,Flag.Data.HeightIso.direct_apply,h.directHeights_apply]
  rfl

end CharTwo.AffineGroup.RationalIso
