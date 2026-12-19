import CharTwo.VertexStageRotate

/-!
# Regularity on Ext without rationality on the coinduced complex

The degree-zero case tests the values in R of a map on a finite
generating family. In positive degree descend regularity from Ext
of the relation module by dimension shift.
-/
namespace CharTwo.Canonical.Stage.Family
noncomputable section
open AffineGroup Direct
set_option autoImplicit false
variable {K R A M : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {L : Internal U}
    {X : G.AlgebraAction R} [AddCommGroup M] [Module K M] [Module R M]
    (Y : Family X M) (P : Presentation L M)

def values (n : ℕ) : extCycles K R M n →ₗ[K] P.index → I K R (n+1) where
  toFun z i := z.val (P.vector i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Module K M] in
theorem values_injective (n : ℕ) : Function.Injective (values P n) :=
  fun _ _ h => Subtype.ext (P.ext (congrFun h))

variable [CharP K 2] [IsScalarTower K R M]

theorem zero_value (z : extCycles K R M 0) (x : M) :
    Regular (fun g => (Y.cycle g z).val x) := by
  let d : R →ₗ[K] I K R 1 := (differential K R 0).restrictScalars K
  obtain ⟨s,hs⟩ := d.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (start_injective K R))
  have hz (y : M) : differential K R 0 (s (z.val y)) = z.val y := by
    have h : z.val y ∈ (differential K R 0).range := by
      rw [Canonical.exact,LinearMap.mem_ker]
      exact (mem_extCycles _).mp z.property y
    obtain ⟨a,ha⟩ := h
    rw [←ha]
    exact congrArg (differential K R 0) (LinearMap.congr_fun hs a)
  have hu := ((Y.regular x).map (z.val.restrictScalars K)).map s
  refine ((Regular.ring_apply X hu).map d).congr fun g => ?_
  change differential K R 0 (action X g 0 (s (z.val (Y.op g x)))) =
    action X g 1 (z.val (Y.op g x))
  exact (action_d X g 0 (s (z.val (Y.op g x)))).symm.trans
    (congrArg (action X g 1) (hz _))

include P in
theorem zero (z : extCycles K R M 0) :
    Regular (fun g => quotient K R M 0 (Y.cycle g z)) := by
  have h : Regular (fun g => Y.cycle g z) :=
    Regular.inject (values P 0) (values_injective P 0)
      (Regular.pi (fun i => Y.zero_value z (P.vector i)))
  exact h.map ((quotient K R M 0).restrictScalars K)

variable [IsNoetherianRing R]

theorem ext_orbit (L : Internal U) (n : ℕ) :
    ∀ {M : Type} [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
    (_P : Presentation L M) (Y : Family X M) (z : extCycles K R M n),
    Regular (fun g => quotient K R M n (Y.cycle g z)) := by
  induction n with
  | zero =>
    intro M _ _ _ _ P Y z
    exact Y.zero P z
  | succ n ih =>
    intro M _ _ _ _ P Y z
    obtain ⟨Q,_⟩ := P.next
    obtain ⟨F,H⟩ := Y.lift P
    obtain ⟨b,hb⟩ := lift_cycle P z
    let t : lifts P n := ⟨(z,b),hb⟩
    have hr := ih Q (Y.restrict P F H) (restriction P n t)
    exact Regular.descend ((down P n).restrictScalars K) ((up P n).restrictScalars K) (shift (n := n) P)
      (fun g => Y.pair g P F H t) hr

end
end CharTwo.Canonical.Stage.Family
