import JointEightArrow

/-! The reduced closed space used for orbit normality lies over the
original P. Its ideal is exactly the one in the compatibility clause. -/
noncomputable section
namespace JointEight
open CategoryTheory TopologicalSpace Char2Atlas TargetBridge FrobBridge FrobBridge.Space
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000

variable {K Y : Type} [Field K] [CharP K 2] [TopologicalSpace Y] {P : LRS K Y}
    [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (g : Generic P) (h : LocallyFT P)
    {Z : Set Y} {U : Opens Y} {ψ : g.sheaf.FMap}

theorem target_mem (Z : Set Y) (s : P.obj U) :
    s ∈ (absoluteSpace P).ideal Z U ↔ s ∈ (supplied (g.cover h)).ideal Z U := by
  refine (mem_ideal (X := absoluteSpace P) (U := U) (Z := Z) (s := s)).trans
    (Iff.trans ?_ (mem_ideal (X := supplied (g.cover h)) (U := U) (Z := Z) (s := s)).symm)
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
    IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  exact not_congr ((isUnit_map_iff (g.stalkIso h x.val) (P.germ x.property s)).symm.trans
    (congrArg IsUnit (g.germ_commutes h x.property s)).to_iff)

theorem actual_stable (k : Stable (X := supplied (g.cover h)) (givenEquiv (g.cover h) ψ) Z) :
    Stable (X := absoluteSpace P) (actual g ψ) Z := by
  intro U s hs
  exact (target_mem g h Z (U := U) (ψ.app U s)).mpr
    (k U s ((target_mem g h Z (U := U) s).mp hs))

variable (hz : IsClosed Z)

def closedArrow :
    letI := local_of_cover (g.cover h).charts (g.cover h).cover
    FrobBridge.Closed.space (representatives (g.cover h).charts (g.cover h).cover) hz ⟶
      absoluteSpace P :=
  letI := local_of_cover (g.cover h).charts (g.cover h).cover
  closedIn (g.cover h) hz ≫ (targetIso g h).hom

theorem closed_kernel (V : Opens Y) :
    RingHom.ker ((closedArrow g h hz).app V) = (absoluteSpace P).ideal Z V := by
  let c := g.cover h
  let := local_of_cover c.charts c.cover
  apply Ideal.ext
  intro s
  rw [RingHom.mem_ker]
  refine Iff.trans ?_ ((target_mem g h Z (U := V) s).trans (supplied_vanishing c Z s)).symm
  change FrobBridge.Closed.quotient g.sheaf.stalks hz V (c.equiv V s) = 0 ↔ _
  rw [← RingHom.mem_ker,FrobBridge.Closed.kernel (representatives c.charts c.cover)]

theorem closed_stalk (z : Z) :
    letI := local_of_cover (g.cover h).charts (g.cover h).cover
    stalkMap (closedArrow g h hz) z =
      (Ideal.Quotient.mk (germIdeal g.sheaf.stalks Z z.val)).comp
        (g.stalkIso h z.val).toRingEquiv.toRingHom := by
  let c := g.cover h
  let := local_of_cover c.charts c.cover
  apply (stalk_exists _ _).unique (stalk_exists _ _).exists.choose_spec
  intro V m s
  change Opens Y at V
  change z.val ∈ V at m
  change P.obj V at s
  exact (congrArg (Ideal.Quotient.mk (germIdeal g.sheaf.stalks Z z.val))
    (g.germ_commutes h m s)).trans (FrobBridge.Closed.quotient_stalk hz z m (c.equiv V s)).symm

#print axioms target_mem
#print axioms actual_stable
#print axioms closed_kernel
#print axioms closed_stalk
end JointEight
end
