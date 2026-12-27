import PhaseTwo.CoverProjection
import PhaseTwo.RepDConnectedLift
import PhaseTwo.CoverTwistDef

/-!
# Uniqueness and the lifting property of the simply connected cover

Any simply connected cover admits a unique lift through each other
connected reductive central isogeny. Between two simply connected
covers the lifts are inverse.
-/
namespace PhaseTwo.Cover
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open _root_.PhaseTwo.DerivedCover
open scoped TensorProduct commutatorElement
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C} {W : AffineGroup K D}
    {π : Y.Hom G} {ρ : Z.Hom G} {p : W.Hom Y} {q : W.Hom Z}

variable [IsAlgClosed K] [CharP K 2]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
attribute [local instance] tensor_finiteType

omit [Algebra.FiniteType K C] in
theorem hom_ext (hy : Y.Reductive) (hρ : CentralIsogeny ρ)
    {u v : Y.Hom Z} (he : ρ.comp u = ρ.comp v) : u = v := by
  let := hy.domain
  let x : Z.Point B := ⟨u.pull⟩
  let y : Z.Point B := ⟨v.pull⟩
  have hx : ρ.point x = ρ.point y := Point.ext (congrArg Hom.pull he)
  have h (u : Y.Hom Z) : Point.extend Y.ε (⟨u.pull⟩ : Z.Point B) = 1 := by
    have e : (1 : Y.Point K).eval = Y.ε := AlgHom.ext fun a => by
      rw [Point.one_eval,Algebra.algebraMap_self_apply]
    rw [← e]
    exact map_one (u.point (R := K))
  have hxy := Rep.finite_lift_unique hρ hx Y.ε ((h u).trans (h v).symm)
  exact Hom.ext (congrArg Point.eval hxy)

theorem universal (hπ : SchemeCover π) (hz : Z.Reductive) (hρ : CentralIsogeny ρ) :
    ∃! f : Y.Hom Z, ρ.comp f = π := by
  have hc := reductive hπ.reductive hz hπ.isogeny hρ
  obtain ⟨e,he⟩ := hπ.simply (left π ρ) hc (left_isogeny hπ.reductive hρ)
  have h : ρ.comp ((right π ρ).comp e.inv) = π := by
    change (ρ.comp (right π ρ)).comp e.inv = _
    rw [← square,← he]
    change π.comp (e.hom.comp e.inv) = _
    rw [e.right]
    rfl
  exact ⟨_,h,fun f hf => hom_ext hπ.reductive hρ (hf.trans h.symm)⟩

theorem compare (hπ : SchemeCover π) (hρ : SchemeCover ρ) :
    ∃ e : Y.Isomorphism Z, ρ.comp e.hom = π := by
  obtain ⟨u,hu,_⟩ := universal hπ hρ.reductive hρ.isogeny
  obtain ⟨v,hv,_⟩ := universal hρ hπ.reductive hπ.isogeny
  refine ⟨⟨u,v,?_,?_⟩,hu⟩
  · apply hom_ext hπ.reductive hπ.isogeny
    change (π.comp v).comp u = _
    rw [hv,hu]
    rfl
  apply hom_ext hρ.reductive hρ.isogeny
  change (ρ.comp u).comp v = _
  rw [hu,hv]
  rfl

omit [Algebra.FiniteType K C] in
theorem unique {k R : Type} [Field k] [Algebra k K] [CommRing R] [Algebra k R]
    {H : AffineGroup k R} {f : Y.Hom (H.extendField K)} (hf : SchemeCover f) :
    CoverTwist.UniqueCover f := by
  intro U _ _ _ W g hg
  exact compare hf hg

end
end PhaseTwo.Cover
