import CharTwo.BarNerveDegreeRetraction
import CharTwo.BarNerveIntertwiners

/-!
# The rational conjugation action on ordinary single-degree quotients
The cycles carry a subrepresentation of the coordinate algebra of
the corresponding power. Quotienting by the actual boundaries gives
a rational representation with the expected equivariant maps.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first

open Bar.FiniteGroup Bar.Nerve.Degree
variable {n m : ℕ}
set_option maxHeartbeats 500000


abbrev NerveH (n : ℕ) := PowerH G.firstGroup n

theorem nervePower_incl (u : G.Dual) (a : Power K G.First n) :
    G.nerveRepresentation.action u (Bar.Nerve.Regular.incl G.firstGroup n a) =
      Bar.Nerve.Regular.incl G.firstGroup n ((G.nervePowerAction n).rep.action u a) := by
  have h := incl_coeff (G.nerveRepresentation_grade u (incl_degree a))
  rw [nerveRepresentation_coeff, Bar.Nerve.Regular.incl_same] at h
  exact h.symm

theorem nervePower_d (n : ℕ) : (G.nervePowerAction n).rep.Intertwines
    (G.nervePowerAction (n+1)).rep (coboundary G.firstGroup n) := by
  apply (intertwines_all _ _ _).mpr
  intro u a
  apply incl_injective G.firstGroup (n+1)
  rw [← nervePower_incl, incl_coboundary, incl_coboundary, ← nervePower_incl]
  exact G.nerveRepresentation_d _ _

theorem nervePower_projection (n : ℕ) : (G.nervePowerAction n).rep.Intertwines
    (G.nervePowerAction n).rep (projection G.firstGroup n) := by
  apply (intertwines_all _ _ _).mpr
  intro u a
  apply incl_injective G.firstGroup n
  rw [← nervePower_incl, incl_projection, incl_projection, ← nervePower_incl]
  exact G.nerveRepresentation_projector _ _

theorem nervePowerClosedRep_exists (n : ℕ) :
    ∃ X : G.Representation (closed G.firstGroup n),
      X.Intertwines (G.nervePowerAction n).rep (closed G.firstGroup n).subtype := by
  apply (G.nervePowerAction n).rep.induce _ Subtype.val_injective
  intro u z
  exact ⟨⟨(G.nervePowerAction n).rep.action u z.val, LinearMap.mem_ker.mpr (by
    rw [← (intertwines_all _ _ _).mp (G.nervePower_d n) u,
      show coboundary G.firstGroup n z.val = 0 from z.prop, map_zero])⟩, rfl⟩

def nervePowerClosedRep (n : ℕ) : G.Representation (closed G.firstGroup n) :=
  (G.nervePowerClosedRep_exists n).choose

theorem nervePowerClosedRep_inclusion (n : ℕ) :
    (G.nervePowerClosedRep n).Intertwines (G.nervePowerAction n).rep (closed G.firstGroup n).subtype :=
  (G.nervePowerClosedRep_exists n).choose_spec

theorem nervePowerClosedRep_action (u : G.Dual) (z : closed G.firstGroup n) :
    ((G.nervePowerClosedRep n).action u z).val = (G.nervePowerAction n).rep.action u z.val :=
  ((intertwines_all _ _ _).mp (G.nervePowerClosedRep_inclusion n) u z).symm

theorem nervePower_cycle (u : G.Dual) (z : closed G.firstGroup n) :
    G.nerveCycle u (cycle G.firstGroup n z) = cycle G.firstGroup n ((G.nervePowerClosedRep n).action u z) := by
  apply Subtype.ext
  rw [nerveCycle_val, cycle_val, cycle_val, nervePowerClosedRep_action, nervePower_incl]

theorem nerveHRep_exists (n : ℕ) :
    ∃ X : G.Representation (G.NerveH n),
      X.Intertwines G.regularAction.rep (total G.firstGroup n) := by
  apply G.regularAction.rep.induce _ (total_injective _ _)
  exact fun u x => total_onto.mp (G.regularAction_grade u (total_mem x))

def nerveHRep (n : ℕ) : G.Representation (G.NerveH n) := (G.nerveHRep_exists n).choose

theorem nerveHRep_total (n : ℕ) :
    (G.nerveHRep n).Intertwines G.regularAction.rep (total G.firstGroup n) :=
  (G.nerveHRep_exists n).choose_spec

theorem nerveHRep_action (u : G.Dual) (x : G.NerveH n) :
    total G.firstGroup n ((G.nerveHRep n).action u x) =
      G.regularAction.rep.action u (total G.firstGroup n x) :=
  ((intertwines_all _ _ _).mp (G.nerveHRep_total n) u x).symm

theorem nerveHRep_class (n : ℕ) :
    (G.nervePowerClosedRep n).Intertwines (G.nerveHRep n) (classMap G.firstGroup n) := by
  apply (intertwines_all _ _ _).mpr
  intro u z
  apply total_injective G.firstGroup n
  rw [nerveHRep_action, total_class, total_class]
  exact (G.regularAction_class u _).trans (congrArg G.firstClass (G.nervePower_cycle u z))


end
end CharTwo.AffineGroup
