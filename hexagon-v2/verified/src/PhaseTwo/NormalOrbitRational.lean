import PhaseTwo.NormalOrbitOrbit

/-! # All-test-algebra equivariance of every orbit coordinate -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.Isomorphism (H.extendField E)}
    {s : Split d W m} {a : Decomposition V P Q}

namespace Grouped
variable (g : Grouped j s a) (u : a.I)

open HeightField

theorem extension_test {T : H.Representation (a.space u)}
    (hT : T.TestMap a.pair.layer (a.space u).subtype) :
    ∃ U : G.Representation (E ⊗[K] a.space u), U.TestMap W (g.embed u) ∧
      (∀ θ : H.Dual, U.action (j.inv.dual (upperDual E θ)) = (T.action θ).baseChange E) ∧
      ∀ i : {l : ↥s.support // g.index l = u},
        U.TestMap (s.cells.act i.val) (g.component u i) := by
  obtain ⟨U,hU⟩ := W.induce (g.embed u) (g.embed_injective u) (g.embed_stable u)
  have ht := (Bar.FiniteGroup.intertwines_all _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr hT)
  have hu := (Bar.FiniteGroup.intertwines_all _ _ _).mp hU
  refine ⟨U,(Representation.intertwines_test _ _ _).mp hU,?_,?_⟩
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
  intro i
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro θ x
  rw [g.component_apply,g.component_apply,← hu,s.read_action]

theorem rational :
    ∃ (T : H.Representation (a.space u)) (U : G.Representation (E ⊗[K] a.space u)),
      T.TestMap a.pair.layer (a.space u).subtype ∧ U.TestMap W (g.embed u) ∧
      (∀ θ : H.Dual, U.action (j.inv.dual (upperDual E θ)) = (T.action θ).baseChange E) ∧
      ∀ i : {l : ↥s.support // g.index l = u},
        U.TestMap (s.cells.act i.val) (g.component u i) := by
  obtain ⟨T,hT⟩ := a.pair.layer.induce (a.space u).subtype (a.space u).subtype_injective
    fun θ x => by rw [Submodule.range_subtype]; exact a.stable u θ _ x.property
  have h := (Representation.intertwines_test _ _ _).mp hT
  obtain ⟨U,hU,he,hx⟩ := g.extension_test u h
  exact ⟨T,U,h,hU,he,hx⟩

end Grouped
end PhaseTwo.NormalOrbit
