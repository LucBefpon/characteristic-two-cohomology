import SchemeMarkedOrder
import SchemeMarkedVertex
import SchemeMarkedInvariant
import PhaseTwo.COrderDegree

/-!
# Symbols on the local invariant ring at the identity

The associated graded for induced order is the Lie invariant ring,
embedded by the same reduction of the local cone as for ordinary
functions. The fraction test uses the original Tate filtration.
-/
namespace SchemeMarked
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.Extension.TangentAndRees
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity PhaseTwo.Spectrum
open PhaseTwo.Manuscript.Local.Germ IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 1050000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) (x : Null G)

abbrev groupAtVertex := groupMark (groupOne red x)
abbrev lieAtVertex := lieMark red (x := x) (lieOrigin red x)
abbrev groupOrder := inducedOrder (groupOne red x) (groupRing red x) (groupVertex red x)
abbrev lieOrder := inducedOrder (lieOrigin red x) (lieRing red x) (lieVertex red x)

theorem group_order_fraction (q : ℕ) (z : Stalk (groupAtVertex red x)) :
    orderGerm (groupOne red x) (groupRing red x) z ∈
        maximalIdeal (Stalk (groupOne red x)) ^ q ↔
      ∃ (t : G.T), t ∈ G.F q ∧ ∃ d : groupRing red x, groupAtVertex red x d ≠ 0 ∧
        η (groupAtVertex red x) d * z = η (groupAtVertex red x) (fromTate red x t) := by
  constructor
  · intro hz
    obtain ⟨d, a, hd, ha⟩ := numerator (groupAtVertex red x) z
    have hd' : groupAtVertex red x (d ^ 2) ≠ 0 := by
      rw [map_pow, hd, one_pow]
      exact one_ne_zero
    rw [← map_pow] at ha
    have hdd : groupOne red x (d ^ 2).val ≠ 0 := hd'
    have hm := (order_fraction_iff _ (groupRing red x) (group_ideal_eq red x) q z
      (a := a) (d := d ^ 2) hdd ha).mp hz
    obtain ⟨t, ht, rfl⟩ := (order_is_image red x q a).mp hm
    exact ⟨t, ht, _, hd', ha⟩
  · rintro ⟨t, ht, d, hd, ha⟩
    exact (order_fraction_iff _ (groupRing red x) (group_ideal_eq red x) q z
      (a := fromTate red x t) (d := d) hd ha).mpr (tate_filtered red x q t ht)

def vertexSymbols : Gr (groupOrder red x) ≃ₐ[K] lieRing red x :=
  (localizeOrder _ (groupRing red x) (group_ideal_eq red x)).symm.trans (actualSymbols red x)

theorem vertexSymbols_localize (z : Gr (orderAtOne red x)) :
    vertexSymbols red x (localizeOrder _ (groupRing red x) (group_ideal_eq red x) z) =
      actualSymbols red x z := by
  rw [vertexSymbols, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

theorem vertexSymbols_degree (q : ℕ) (z : Gr (groupOrder red x)) :
    vertexSymbols red x z ∈ polynomial red x q ↔ z ∈ grade K (groupOrder red x) q := by
  obtain ⟨z, rfl⟩ := (localizeOrder _ (groupRing red x) (group_ideal_eq red x)).surjective z
  rw [vertexSymbols_localize, actualSymbols_degree, localizeOrder_degree]

theorem vertexSymbols_val (z : Gr (groupOrder red x)) :
    (vertexSymbols red x z).val = tangentMap red x ((vertexLocalization red x).symm
      (orderInCone _ (groupRing red x) (group_ideal_eq red x) z)) := by
  obtain ⟨z, rfl⟩ := (localizeOrder _ (groupRing red x) (group_ideal_eq red x)).surjective z
  rw [vertexSymbols_localize, actualSymbols_val, orderInCone_square]
  exact congrArg (tangentMap red x) ((vertexLocalization red x).symm_apply_apply _).symm

theorem vertexSymbols_tate (q : ℕ) (t : G.T) (ht : t ∈ G.F q) :
    ∃ h : η (groupAtVertex red x) (fromTate red x t) ∈ groupOrder red x q,
      vertexSymbols red x (term _ q _ h) = fromExt red x (red.extSymbol (term G.F q t ht)) := by
  refine ⟨localizeOrder_mem _ (groupRing red x) (tate_filtered red x q t ht), ?_⟩
  erw [← localizeOrder_term _ _ (group_ideal_eq red x) (tate_filtered red x q t ht), vertexSymbols_localize]
  exact Subtype.ext ((actualSymbols_term red x q t ht).trans (fromExt_val red x _).symm)

end
end SchemeMarked

#print axioms SchemeMarked.group_order_fraction
#print axioms SchemeMarked.vertexSymbols_localize
#print axioms SchemeMarked.vertexSymbols_degree
#print axioms SchemeMarked.vertexSymbols_val
#print axioms SchemeMarked.vertexSymbols_tate
