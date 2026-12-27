import PhaseTwo.ManuscriptEarlySpecialScaleOrbit
import PhaseTwo.ManuscriptOrbitLieGroup
import PhaseTwo.ManuscriptOrbitTranslationGroup

/-! # The scalar quotient and its translating subgroup -/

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

/-- A presentation of the fppf quotient of SL by the scalar subgroup μₚ. -/
structure ScalarQuotient (π : (group K n).Hom G) (p : ℕ) : Prop where
  divides : p ∣ n + 1
  isogeny : CentralIsogeny π
  kernel : ∀ (D : Type) [CommRing D] [Algebra K D] (g : (group K n).Point D),
    π.point g = 1 ↔ ∃ u : Dˣ, u ^ p = 1 ∧ g = scale K n u

variable [Algebra K R]
omit [NeZero n] [CharP K 2] in
theorem scale_one : scale K n (1 : Rˣ) = 1 := by
  apply (points K n R).injective
  rw [map_one]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [scale_entry K _ (one_pow _)]
  exact Matrix.one_apply.symm

omit [NeZero n] [CharP K 2] in
theorem entry_ring (t : Fin n → Rˣ) (i : I n) :
    ((torus K n).splitMap.hom R t).eval (entry K n i i) = ↑(ringCharacter (letter i) t) := by
  have h : (torus K n).splitMap.pull (entry K n i i) =
      AddMonoidAlgebra.single (letter i) 1 := by
    apply SplitMap.laurent_ext
    intro u
    rw [← (torus K n).splitMap.hom_eval,Torus.splitMap_ground,torus_entry,ite_eq_left rfl,
      SplitMap.eval_single,one_smul]
    rfl
  rw [SplitMap.hom_eval,h,SplitMap.eval_single,one_smul]
  rfl

theorem powered {M : Type} [Monoid M] {x : M} {r s : ℕ} (h : r ∣ s) (hx : x ^ r = 1) :
    x ^ s = 1 := by
  obtain ⟨z,rfl⟩ := h
  rw [pow_mul,hx,one_pow]

namespace ScalarQuotient
variable (q : ScalarQuotient π p) (a : Label K y)

omit [Algebra.FiniteType K A] in
include q in
theorem minus (hs : 2 * rk y < n+1) (D : Type) [CommRing D] [Algebra K D] :
    Translation.minus π (flag K n) a.w D = ⊥ := by
  rw [a.rank] at hs
  obtain ⟨i,hi⟩ := a.hs.exists_fixed hs
  apply eq_bot_iff.mpr
  intro z hz
  rw [Translation.minus_iff] at hz
  obtain ⟨hk,t,ht,he⟩ := hz
  obtain ⟨u,hu,rfl⟩ := (q.kernel D _).mp hk
  have h := ht (letter i) ((mem_fixedLattice _ _).mpr (by rw [a.hp,hi]))
  have e : (u : D) = 1 := by
    have e := entry_ring (K := K) t i
    change (torus K n).splitMap.hom D t = _ at he
    rw [he,← points_entry,scale_entry K u (powered q.divides hu),
      ite_eq_left rfl,h,Units.val_one] at e
    exact e
  rw [show u = 1 from Units.ext e,scale_one]
  exact Subgroup.one_mem _

omit [Algebra.FiniteType K A] in
include q in
theorem minus_lie (hs : 2 * rk y < n+1) :
    LieTranslation.minus π (flag K n) a.w = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  rw [LieTranslation.step_minus,q.minus a hs,Subgroup.mem_bot] at hv
  change v = 0
  exact step_injective (hv.trans (dual_zero _).symm)

end ScalarQuotient

end
end PhaseTwo.Manuscript.Special
