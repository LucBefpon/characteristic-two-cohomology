import PhaseTwo.ManuscriptEarlySpecialVertexSpan

/-! # The two normality tests for a scalar quotient below half rank -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

namespace ScalarQuotient
variable (q : ScalarQuotient π p) (red : G.Reductive) (a : Label K y)

include q red in
theorem relates (y : Null (group K n)) :
    π.point (expPoint (reductive K n) y).val = (expPoint red (lieImage π y)).val :=
  (expPoint_commutes_centralIsogeny (reductive K n) red q.isogeny y).symm

include q in
def groupMark : Translation.Mark red (reductive K n) π (lieImage π y) y (flag K n) a.w :=
  ⟨q.isogeny,data K n,_,a.hw,(expPoint _ _).property,a.ho,
    isConj_iff.mpr ⟨a.g,(expPoint_equivariant (reductive K n) a.g y).symm⟩,q.relates red y⟩

include q in
def lieMark : LieTranslation.Mark red (reductive K n) π (lieImage π y) y (flag K n) a.w :=
  ⟨q.isogeny,data K n,_,a.hw,(expPoint _ _).property,a.ho,
    isConj_iff.mpr ⟨a.g,(expPoint_equivariant (reductive K n) a.g y).symm⟩,rfl⟩

omit [Algebra.FiniteType K A] [NeZero n] in
include q in
theorem kernel_iff : π.tangent.ker = ⊥ ↔ ¬Even p := by
  constructor
  · intro e hp
    obtain ⟨v,hv,ht⟩ := q.even_kernel hp
    rw [e,Submodule.mem_bot] at hv
    rw [hv,map_zero] at ht
    exact zero_ne_one ht
  intro hp
  exact q.odd_kernel (Nat.not_even_iff_odd.mp hp)

include q red in
theorem both_iff (hy : 0 < rk y) (hs : 2*rk y < n+1) :
    (IsIntegrallyClosed (GroupCoord red (lieImage π y)) ↔ ¬Even p) ∧
    (IsIntegrallyClosed (AstraSprint.Orbit.Coord (lieImage π y).property) ↔ ¬Even p) := by
  obtain ⟨a⟩ := label K y
  have hg := q.groupMark red a
  have hl := q.lieMark red a
  obtain ⟨hlv,hgv⟩ := vertex_span hy
  obtain ⟨hgn,hln⟩ := both_normal K y
  have he : LieTranslation.minus π (flag K n) a.w = ManuscriptOrbit.tangent hg.equations :=
    LieTranslation.minus_tangent fun _ _ _ => rfl
  rw [hg.normal_criterion,hl.normal_criterion,← he,q.minus_lie a hs,Translation.vertical,
    LieTranslation.vertical,hgv,hlv,top_inf_eq,q.kernel_iff,and_iff_right hgn,and_iff_right hln]
  exact ⟨Iff.rfl,Iff.rfl⟩

end ScalarQuotient

end
end PhaseTwo.Manuscript.Special
