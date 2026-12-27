import PhaseTwo.SplitField
import PhaseTwo.HeightConjugateExtension

/-! # Transport of a split torus chart to a larger geometric field -/
namespace PhaseTwo.SplitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice HeightConjugate UpperField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

theorem tuple_ext [IsAlgClosed K] [CharP K 2] {r : ℕ} {f g : G.SplitMap r}
    (h : ∀ t, f.hom K t = g.hom K t) {S : Type} [CommRing S] [Algebra K S]
    (t : Fin r → Sˣ) : f.hom S t = g.hom S t := by
  have e (a : A) : f.pull a = g.pull a := by
    let := splitTorus_finiteType K r
    apply (splitTorus K r).separating_of_smooth (splitTorus_smooth K r)
    intro p
    have w := congrArg (fun z : G.Point K => z.eval a) (h (SplitMap.tuple p.eval))
    simpa only [SplitMap.hom_eval,SplitMap.eval_tuple] using w
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [f.hom_eval,g.hom_eval,e]

variable {D L : Type} [Field D] [Field L] [Algebra K D] [Algebra K L]
    [Algebra D L] [IsScalarTower K D L] [IsAlgClosed D] [CharP D 2]

omit [Algebra K L] [IsScalarTower K D L] in
theorem lift_chart {P : (G.extendField D).Flag} {σ : (splitTorus K P.rank).Hom G}
    (h : ∀ t, (σ.scalarExtension D).point (parameter K t) = P.T.τ t)
    (t : TorusPoints L P.rank) : P.T.splitMap.hom L t = (scalar D (asSplit σ)).hom L t := by
  apply tuple_ext _ t
  intro s
  rw [P.T.splitMap_ground,← h]
  apply (G.restrictPoint D D).injective
  rw [scalar_restrict,σ.scalarExtension_point D,parameter,MulEquiv.apply_symm_apply,asSplit_point]

variable [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
theorem Marked.ascent (red : G.Reductive) (h : Marked G D)
    (L : Type) [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L]
    [CharP L 2] [IsAlgClosed L] : Marked G L := by
  obtain ⟨P,σ,hσ⟩ := h
  obtain ⟨d⟩ := P.data_exists (red.extendField D)
  let F := extendedFlag L (red.extendField D) d
  let j := G.towerIso D L
  refine ⟨j.reverse.moveFlag F,σ,fun t => ?_⟩
  rw [Isomorphism.move_τ]
  change TorusPoints L P.rank at t
  change (σ.scalarExtension L).point (parameter K t) = j.inv.point ((scalar_torus L P.T).τ t)
  apply (G.restrictPoint L L).injective
  rw [σ.scalarExtension_point L,parameter,MulEquiv.apply_symm_apply]
  rw [← G.towerIso_point D L (j.inv.point _),j.hom_point,
    scalar_ground,lift_chart hσ,scalar_restrict,asSplit_point]

end
end PhaseTwo.SplitField
