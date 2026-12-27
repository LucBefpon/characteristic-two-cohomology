import PhaseTwo.GroundFiltrationBlock
import PhaseTwo.HeightKernelExact

/-! # Schematically equivariant induced sections over the original field -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [Infinite L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundSection HeightKernel
variable {P Q T : Submodule K M} {μ : F.P}


/-- A single filtration factor. The compatibility with all coefficient
operators gives the same induced quotient on every commutative test algebra. -/
structure Factor (d : F.Data) (V : G.frobeniusTwist.Representation M)
    (P Q : Submodule K M) (μ : F.P) where
  le : P ≤ Q
  stable : V.CoeffStable Q
  dominant : d.Dominant μ
  q : Q →ₗ[K] GroundSection.induced d μ
  onto : Function.Surjective q
  ker : ∀ x : Q, q x = 0 ↔ x.val ∈ P
  act : ∀ u (x : Q), (q ⟨V.action u x.val,stable u _ x.property⟩).val =
    G.frobeniusTwist.leftRegular.rep.action u (q x).val

namespace Factor
variable (s : Factor d V P Q μ)

include s in
theorem inside : V.CoeffStable P := by
  intro u x hx
  let y : Q := ⟨x,s.le hx⟩
  refine (s.ker ⟨V.action u x,s.stable u x y.property⟩).mp ?_
  apply Subtype.ext
  rw [s.act u y,(s.ker y).mpr hx,Submodule.coe_zero,map_zero]

include s in
theorem target :
    G.frobeniusTwist.leftRegular.rep.CoeffStable (GroundSection.induced d μ) := by
  intro u x hx
  obtain ⟨y,hy⟩ := s.onto ⟨x,hx⟩
  have he := s.act u y
  rw [hy] at he
  exact he ▸ (s.q ⟨_,s.stable u _ y.property⟩).property

theorem rational :
    ∃ (X : G.frobeniusTwist.Representation P) (Y : G.frobeniusTwist.Representation Q)
      (W : G.frobeniusTwist.Representation (GroundSection.induced d μ)),
      X.TestMap V P.subtype ∧ Y.TestMap V Q.subtype ∧
      W.TestMap G.frobeniusTwist.leftRegular.rep (GroundSection.induced d μ).subtype ∧
      UniversalExact X Y W (Submodule.inclusion s.le) s.q := by
  obtain ⟨X,hX⟩ := V.induce P.subtype P.subtype_injective fun u x => by
    rw [Submodule.range_subtype]; exact s.inside u _ x.property
  obtain ⟨Y,hY⟩ := V.induce Q.subtype Q.subtype_injective fun u x => by
    rw [Submodule.range_subtype]; exact s.stable u _ x.property
  obtain ⟨W,hW⟩ := G.frobeniusTwist.leftRegular.rep.induce (GroundSection.induced d μ).subtype
    (Submodule.injective_subtype _) fun u x => by
      rw [Submodule.range_subtype]; exact s.target u _ x.property
  have hx := (Bar.FiniteGroup.intertwines_all _ _ _).mp hX
  have hy := (Bar.FiniteGroup.intertwines_all _ _ _).mp hY
  have hw := (Bar.FiniteGroup.intertwines_all _ _ _).mp hW
  refine ⟨X,Y,W,(Representation.intertwines_test _ _ _).mp hX,
    (Representation.intertwines_test _ _ _).mp hY,(Representation.intertwines_test _ _ _).mp hW,
    universal_exact ?_ ?_ (Submodule.inclusion_injective _) ?_ s.onto⟩
  · apply (Representation.intertwines_test _ _ _).mp
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro u x
    exact Subtype.ext ((hy u _).symm.trans (hx u x))
  · apply (Representation.intertwines_test _ _ _).mp
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro u x
    apply Subtype.ext
    exact (hw u _).symm.trans ((s.act u x).symm.trans
      (congrArg (fun y : Q => (s.q y).val) (Subtype.ext (hy u x))))
  rw [LinearMap.exact_iff,Submodule.range_inclusion]
  exact Submodule.ext s.ker

end Factor

def Link (d : F.Data) (V : G.frobeniusTwist.Representation M)
    (P Q : Submodule K M) : Prop :=
  P ≤ Q ∧ V.CoeffStable Q ∧ (P = Q ∨ ∃ μ, Nonempty (Factor d V P Q μ))

abbrev Series (d : F.Data) (V : G.frobeniusTwist.Representation M) :=
  CharTwo.Chain (Link d V)

theorem Series.trans (h : Series d V P Q) (g : Series d V Q T) : Series d V P T :=
  ABDegree.series_induction (C := Series d V P) g h fun _ _ _ ch s => CharTwo.Chain.snoc ch s

end
end PhaseTwo.GroundFiltration
