import PhaseTwo.IsotypicOrbitAction

/-! # The orbit equivalence consists of test-algebra intertwiners -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
open GroundFiltration GroundSection
variable {E B N L : Type} [Field E] [CharP E 2] [CommRing B] [Algebra E B]
    [AddCommGroup N] [Module E N] {G : AffineGroup E B}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {σ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {W : G.frobeniusTwist.Representation N} {m : ℤ} {c : F.P → ℕ}
    (s : Split d W m c)
variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.frobeniusTwist.Isomorphism (H.extendField E)}
open HeightKernel GaloisLayer
namespace Grouped
variable {s} {a : Decomposition V P Q} (g : Grouped j s a)

open HeightField
theorem rational (u : a.I) :
    ∃ (T : H.Representation (a.space u))
      (U : G.frobeniusTwist.Representation (E ⊗[K] a.space u)),
      T.TestMap a.pair.layer (a.space u).subtype ∧
      U.TestMap W (g.embed u) ∧
      (∀ θ : H.Dual, U.action (j.inv.dual (upperDual E θ)) = (T.action θ).baseChange E) ∧
      ∀ (i : {l : ↥s.support // g.index l = u}) (k : Fin (c i.val.val)),
        U.TestMap (labelRep s i.val) (g.component u i k) := by
  obtain ⟨T,hT⟩ := a.pair.layer.induce (a.space u).subtype (a.space u).subtype_injective
    fun θ x => by rw [Submodule.range_subtype]; exact a.stable u θ _ x.property
  obtain ⟨U,hU⟩ := W.induce (g.embed u) (g.embed_injective u) (g.embed_stable u)
  have ht := (Bar.FiniteGroup.intertwines_all _ _ _).mp hT
  have hu := (Bar.FiniteGroup.intertwines_all _ _ _).mp hU
  refine ⟨T,U,(Representation.intertwines_test _ _ _).mp hT,
    (Representation.intertwines_test _ _ _).mp hU,?_,?_⟩
  · intro θ
    have hθ : (a.pair.layer.action θ).comp (a.space u).subtype =
        (a.space u).subtype.comp (T.action θ) := LinearMap.ext (ht θ)
    apply LinearMap.ext
    intro x
    apply g.embed_injective
    rw [← hu]
    change W.action _ (g.change.e _) = g.change.e _
    rw [g.change.action,← LinearMap.comp_apply,← LinearMap.baseChange_comp,hθ,
      LinearMap.baseChange_comp,LinearMap.comp_apply]
  intro i k
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro θ x
  rw [g.component_apply,g.component_apply,← hu]
  exact (regroup_action s θ _ _ _).symm

end Grouped
end
end PhaseTwo.Isotypic
