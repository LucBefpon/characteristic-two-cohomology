import RealizationWordDensity
import RealizationDifferentiation

/-! # Torus and simple differentials test submodule stability -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (e : Match d E) (P : Pins E)
variable {M : Type} [AddCommGroup M] [Module L M] (V : H.Representation M)
open Construction (Node)
variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]

theorem stable (g : Geometry E) (S : Submodule L M)
    (ht : ∀ (t : TorusPoints L F.rank) x, x ∈ S → V.onPoints (D.T.τ (torusMap e t)) x ∈ S)
    (hp : ∀ (i : Node d) x, x ∈ S → raising e P V i x ∈ S)
    (hm : ∀ (i : Node d) x, x ∈ S → lowering e P V i x ∈ S) :
    Weights.Stable V.onPoints S := by
  have hl (a : Letter d L) : ∀ x ∈ S, V.onPoints (letter e P a) x ∈ S := by
    cases a with
    | torus t => exact ht t
    | pos i z => exact flow_stable V (pinAt e P i).plus g.separating S (hp i) z
    | neg i z => exact flow_stable V (pinAt e P i).minus g.separating S (hm i) z
  have hw (w : List (Letter d L)) (x) (hx : x ∈ S) : V.onPoints (word e P w) x ∈ S := by
    induction w with
    | nil => rwa [word,map_one,one_apply_eq_self]
    | cons a w ih => rw [word,map_mul,mul_apply_eq_comp];exact hl _ _ ih
  intro u x hx
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff L _).mp
  intro f
  have hz : V.coeff (f.comp S.mkQ) x = 0 := by
    apply word_dense e P g
    intro w
    rw [← H.regular_apply,V.regular_coeff,LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S).mpr (hw w x hx),map_zero]
  change (f.comp S.mkQ) (V.onPoints u x) = 0
  rw [← V.regular_coeff,hz,map_zero];rfl

#print axioms stable
end PhaseTwo.Manuscript.Forms.Comparison
