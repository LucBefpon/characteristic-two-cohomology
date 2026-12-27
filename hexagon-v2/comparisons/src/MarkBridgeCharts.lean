import MarkBridgeInterval
import PhaseTwo.ManuscriptIntervalCharts

/-!
# The four actual marked rows and the group mark before conjugation

Use the restriction maps from Theorem C also on invariant spectra. The
closed marks and the two ambient evaluations are explicit in each row.
-/
namespace MarkBridge
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity PhaseTwo.Spectrum PhaseTwo.Interval
open PhaseTwo.ManuscriptOrbit.Models PhaseTwo.ManuscriptInterval
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000

variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {Q : AffineGroup K B}
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C] {M : AffineGroup K C}
    {red : G.Reductive} {x x₀ : Null G} {n : G.Point K} {hi : n^2 = 1}
    {k c : GroupCoord red x →ₐ[K] K} {l : Coord x.property →ₐ[K] K}
    {redQ : Q.Reductive} {z : Null Q} {redM : M.Reductive} {zM : Null M} {r : ℕ}

/-- In the Tate row the interval construction goes through the inverse
splitting. It gives exactly restriction from Tate on all elements. -/
theorem tate_eq (red : G.Reductive) (x : Null G) : tateRes red x = fromTate red x :=
  AlgHom.ext fun a => Subtype.ext (tateRes_apply red x a)

theorem ext_eq (red : G.Reductive) (x : Null G) : extRes red x = fromExt red x := rfl

/-- The invariant rows are on M. The ordinary rows are on Q = M'.
All four comparisons have the same number of affine coordinates. -/
structure FourComparisons (k : GroupCoord red x →ₐ[K] K) (l : Coord x.property →ₐ[K] K)
    (n : G.Point K) (hi : n^2 = 1) (x₀ : Null G) (redQ : Q.Reductive) (z : Null Q)
    (redM : M.Reductive) (zM : Null M) (r : ℕ) where
  involutions : Comparison (groupRes red x) (groupRes redQ z) k (groupOne redQ z)
    (involutionEval n hi) (involutionEval (1 : Q.Point K) (one_pow 2)) r
  nullcone : Comparison (quotient x.property) (quotient z.property) l (lieOrigin redQ z)
    (coneEval x₀.val x₀.property) (coneEval (G := Q) 0 Q.local_rsq_zero) r
  tate : Comparison (fromTate red x) (fromTate redM zM) (groupMark k)
    (groupMark (groupOne redM zM)) (tateMark n hi) (tateMark (1 : M.Point K) (one_pow 2)) r
  ext : Comparison (fromExt red x) (fromExt redM zM) (lieMark red l)
    (lieMark redM (lieOrigin redM zM)) (extMark red x₀) (extMark redM ⟨0,M.local_rsq_zero⟩) r

theorem charts (h : Charts k l n hi x₀ redQ z redM zM r) :
    Nonempty (FourComparisons k l n hi x₀ redQ z redM zM r) := by
  have ht := h.tate
  rw [tate_eq, tate_eq] at ht
  obtain ⟨I⟩ := atMarks h.involutions
  obtain ⟨N⟩ := atMarks h.nullcone
  obtain ⟨T⟩ := atMarks ht
  obtain ⟨E⟩ := atMarks h.ext
  exact ⟨I, N, T, E⟩

theorem FourComparisons.toCharts (L : FourComparisons k l n hi x₀ redQ z redM zM r) :
    Charts k l n hi x₀ redQ z redM zM r := by
  refine ⟨L.involutions.toAtMarks, L.nullcone.toAtMarks, ?_, L.ext.toAtMarks⟩
  rw [tate_eq, tate_eq]
  exact L.tate.toAtMarks

/-- Transport the restriction diagram itself, on its ambient and closed
rings simultaneously. Both group rows use the same conjugating element. -/
theorem at_original (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hk : k.comp (groupRestrict red x) = n.eval)
    (hn : IsConj (expPoint red x₀).val n) (h : Four k l redQ z redM zM r) :
    Four c l redQ z redM zM r := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hn.symm
  rw [← hg] at h₀
  have hc := on_unique (group_mark g hk) h₀
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let := group_finite red x
  let := G.H_finiteType
  let := Algebra.FiniteType.of_surjective G.barExt.toAlgHom G.barExt.surjective
  let := Algebra.FiniteType.of_surjective (PhaseTwo.splitting red).toAlgHom
    (PhaseTwo.splitting red).surjective
  let := (group_properties red x).1
  refine ⟨?_, h.nullcone, ?_, h.ext, h.bar⟩
  · exact h.involutions.change (Isomorphism.actEquiv (G.involutionAction red.smooth) g⁻¹)
      (Isomorphism.actEquiv (groupAction red x) g⁻¹) AlgEquiv.refl AlgEquiv.refl
      (AlgHom.ext (Equivariant.on_act (group_model red x).equiv g⁻¹)) rfl hc rfl
  have ht := h.tate
  rw [tate_eq, tate_eq] at ht ⊢
  refine ht.change (Isomorphism.actEquiv G.tateAction g⁻¹)
    (Isomorphism.actEquiv (onGroupRing red x) g⁻¹) AlgEquiv.refl AlgEquiv.refl
    (AlgHom.ext (Equivariant.on_act (fromTate_rational red x) g⁻¹)) rfl ?_ rfl
  rw [← hc]
  exact AlgHom.ext fun a => congrArg k
    (Equivariant.on_act (first_equivariant (groupAction red x) red.smooth) g⁻¹ a).symm

/-- One set of residual data suffices at the original group point and
at its normalized open representative. Both choices keep the Lie marks. -/
theorem both_marks (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : l.comp (lieRestrict x) = G.model.atVector x₀.val)
    (hk : k.comp (groupRestrict red x) = n.eval)
    (hn : IsConj (expPoint red x₀).val n) (h : Four k l redQ z redM zM r) :
    Nonempty (FourComparisons k l n (On.orbit hn).square x₀ redQ z redM zM r) ∧
    Nonempty (FourComparisons c l (expPoint red x₀).val (expPoint red x₀).property
      x₀ redQ z redM zM r) := by
  have h' := at_original h₀ hk hn h
  exact ⟨charts (h.charts (marked hk hl (On.orbit hn).square)),
    charts (h'.charts (marked h₀ hl (expPoint red x₀).property))⟩

end
end MarkBridge

#print axioms MarkBridge.tate_eq
#print axioms MarkBridge.ext_eq
#print axioms MarkBridge.FourComparisons
#print axioms MarkBridge.charts
#print axioms MarkBridge.FourComparisons.toCharts
#print axioms MarkBridge.at_original
#print axioms MarkBridge.both_marks
