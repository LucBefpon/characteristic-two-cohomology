import RealizationPinBracket
import RealizationDescent

/-! # Simple raising and lowering in an arbitrary rational representation

All indices are on the source lattice. The equations identify the
normalized mixed commutators on the target without any scalar choices
besides a set of actual release pins.
-/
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
open Construction (comm Node nodeRoot br)
variable {a b : D.P} {x : M}

def pinAt (i : Node d) : Pin E (e.wt i.val) :=
  P _ ((e.positive _).mpr (nodeRoot i))

variable [CharZero L] [IsAlgClosed L]

def step (p : D.Parameter a) : Module.End L M :=
  V.action (Forms.Parameter.vector p).val

def raising (i : Node d) := step V (pinAt e P i).plus
def lowering (i : Node d) := step V (pinAt e P i).minus
def corootOp (i : Node d) := V.action (toral E (e.wt i.val)).val

omit [CharZero L] in
theorem shift (p : D.Parameter a) (hx : x ∈ E.weights.eig V.onPoints b) :
    step V p x ∈ E.weights.eig V.onPoints (b+a) := by
  apply (E.eig_iff V).mpr
  intro t
  have he := congrArg V.action (D.T.weight_dual (parameterWeight p) t)
  rw [map_mul,map_smul,map_mul] at he
  change V.onPoints (D.T.τ t) * step V p =
    (character a t : L) • (step V p * V.onPoints (D.T.τ t)) at he
  rw [← mul_apply_eq_comp,he,LinearMap.smul_apply,mul_apply_eq_comp,
    (E.eig_iff V).mp hx t,map_smul,character_add,Units.val_mul,smul_smul,mul_comm]

omit [CharZero L] in
theorem on_weight (i : Node d) (c : F.P) (hx : x ∈ E.weights.eig V.onPoints (e.wt c)) :
    corootOp e V i x = (Lattice.pair c (d.coroot i.val) : L) • x := by
  let v := toral E (e.wt i.val)
  have ht : v ∈ subgroupLie D.T.τ.range :=
    (D.T.cocharacter_velocity (E.coroot (e.wt i.val))).choose_spec.toral
  have hp : D.T.dChar (e.wt c) v = (Lattice.pair c (d.coroot i.val) : L) := by
    rw [← e.coroot i.val (nodeRoot i) c]
    exact (D.T.cocharacter_velocity (E.coroot (e.wt i.val))).choose_spec.pairing _
  apply Representation.dual_ext (K := L)
  intro f
  have he : v.val.lin (V.coeff f x) = v.val.lin (f x • D.T.charLift (e.wt c)) := by
    apply D.T.tangent_restrict ht
    intro t
    rw [← H.regular_apply,V.regular_coeff,(E.eig_iff V).mp hx t,map_smul,map_smul,
      D.T.charLift_eval,smul_eq_mul,smul_eq_mul,mul_comm]
  change f (V.action v.val x) = _
  rw [← V.coeff_eval,he,map_smul,← D.T.dChar_apply,hp,map_smul,
    smul_eq_mul,smul_eq_mul,mul_comm]

omit [CharZero L] in
theorem off_diagonal (g : Geometry E) {i j : Node d} (hn : i ≠ j) :
    comm (Forms.Parameter.vector (pinAt e P i).plus)
      (Forms.Parameter.vector (pinAt e P j).minus) = 0 := by
  have hw := comm_weight (parameterWeight (pinAt e P i).plus)
    (parameterWeight (pinAt e P j).minus)
  rw [← sub_eq_add_neg,← map_sub] at hw
  have hn' : e.wt (i.val-j.val) ≠ 0 :=
    e.wt.map_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hn (Subtype.ext h)))
  by_contra h
  rcases g.support _ hn' _ h hw with he|he
  · exact (mem_simpleRoots.mp i.property).2 _ ((e.positive _).mp he) _
      (nodeRoot j) (sub_add_cancel _ _)
  rw [← map_neg,neg_sub] at he
  exact (mem_simpleRoots.mp j.property).2 _ ((e.positive _).mp he) _
    (nodeRoot i) (sub_add_cancel _ _)

theorem mixed (g : Geometry E) (i j : Node d) :
    br (raising e P V i) (lowering e P V j) = if i = j then corootOp e V i else 0 := by
  have he (v w : H.lie) : br (V.action v.val) (V.action w.val) = V.action (comm v w).val := by
    change _ = V.action (v.val*w.val-w.val*v.val)
    rw [map_sub,map_mul,map_mul]
    rfl
  unfold raising lowering step
  rw [he]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,pin_bracket g ((e.positive _).mpr (nodeRoot i))]
    rfl
  rw [ite_eq_right h,off_diagonal e P g h]
  exact map_zero V.action

#print axioms shift
#print axioms on_weight
#print axioms mixed
end PhaseTwo.Manuscript.Forms.Comparison
