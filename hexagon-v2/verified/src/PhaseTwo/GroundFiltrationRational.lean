import PhaseTwo.GroundFiltrationStep

/-! # All projections, summand inclusions and both directions of a split layer are rational over K -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundSection HeightKernel
variable {P Q T : Submodule K M} {μ : F.P}
variable {m : ℤ} {c : F.P → ℕ} (s : Split d V m c)
namespace Split
open scoped Classical


theorem act_component (u : G.frobeniusTwist.Dual) (x : M) (j : Index s.support c) :
    G.frobeniusTwist.leftRegular.rep.action u (s.e x j).val = (s.e (V.action u x) j).val :=
  (Bar.FiniteGroup.intertwines_all _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr (s.equivariant j)) u x

theorem stable (j : Index s.support c) :
    G.frobeniusTwist.leftRegular.rep.CoeffStable (GroundSection.induced d j.1.val) := by
  intro u x hx
  let y : Block d s.support c := Pi.single j ⟨x,hx⟩
  have he := s.act_component u (s.e.symm y) j
  rw [s.e.apply_symm_apply,show y = Pi.single j ⟨x,hx⟩ from rfl,Pi.single_eq_same] at he
  exact he.symm ▸ (s.e (V.action u (s.e.symm y)) j).property

theorem representations :
    ∃ (W : G.frobeniusTwist.Representation (Block d s.support c))
      (U : ∀ j : Index s.support c,
        G.frobeniusTwist.Representation (GroundSection.induced d j.1.val)),
      V.TestMap W s.e.toLinearMap ∧ W.TestMap V s.e.symm.toLinearMap ∧
      ∀ j, (U j).TestMap G.frobeniusTwist.leftRegular.rep (GroundSection.induced d j.1.val).subtype ∧
        W.TestMap (U j) (LinearMap.proj j) := by
  obtain ⟨W,hW⟩ := V.induce s.e.symm.toLinearMap s.e.symm.injective fun u x =>
    by rw [LinearMap.range_eq_top.mpr s.e.symm.surjective]; exact Submodule.mem_top
  have hw := (Bar.FiniteGroup.intertwines_all _ _ _).mp hW
  have he (u : G.frobeniusTwist.Dual) (x : M) : W.action u (s.e x) = s.e (V.action u x) := by
    apply s.e.symm.injective
    exact (hw u (s.e x)).symm.trans (by simp)
  have each (j : Index s.support c) :=
    G.frobeniusTwist.leftRegular.rep.induce (GroundSection.induced d j.1.val).subtype
      (Submodule.injective_subtype _) fun u x => by
        rw [Submodule.range_subtype]; exact s.stable j u _ x.property
  choose U hu using each
  refine ⟨W,U,(Representation.intertwines_test _ _ _).mp
    ((Bar.FiniteGroup.intertwines_all _ _ _).mpr he),
    (Representation.intertwines_test _ _ _).mp hW,fun j =>
    ⟨(Representation.intertwines_test _ _ _).mp (hu j),?_⟩⟩
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  obtain ⟨y,rfl⟩ := s.e.surjective x
  apply Subtype.ext
  change ((U j).action u (s.e y j)).val = (W.action u (s.e y) j).val
  rw [he]
  exact ((Bar.FiniteGroup.intertwines_all _ _ _).mp (hu j) u _).symm.trans
    (s.act_component u y j)

end Split
end
end PhaseTwo.GroundFiltration
