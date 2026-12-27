import RatPointResolution
import RatPack

/-!
# The composition pairing directly on resolutions of natural actions

A lift has only degreewise k-linear maps, tested for equivariance over
all algebras. Every fixed cocycle has such a lift, and every such lift
computes the prescribed product in the printed ring.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {p q i j : ℕ}

namespace PointResolution
variable (J : PointResolution G)

structure Lift (p : ℕ) where
  f : ∀ i j, i+p = j → J.V i →ₗ[K] J.V j
  equivariant : ∀ i j h, (J.action i).Equivariant (J.action j) (f i j h)
  chain : ∀ i j (h : i+p = j) x, J.d j (f i j h x) =
    f (i+1) (j+1) ((Nat.succ_add i p).trans (congrArg Nat.succ h)) (J.d i x)

namespace Lift
variable {J} (F : J.Lift p)

def Starts (z : J.inv.Z p) : Prop := F.f 0 p (Nat.zero_add p) (J.start 1) = z.val.val

def applyCycle (w : J.inv.Z q) : J.inv.Z (p+q) :=
  ⟨⟨F.f q (p+q) (Nat.add_comm q p) w.val.val,
    PointRep.map_fixed (F.equivariant _ _ _) w.val.property⟩, LinearMap.mem_ker.mpr
      (Subtype.ext (show J.d (p+q) (F.f q (p+q) (Nat.add_comm q p) w.val.val) = 0 by
        have hw : J.d q w.val.val = 0 := congrArg Subtype.val (J.inv.closed w)
        rw [F.chain, hw, map_zero]))⟩

theorem applyCycle_val (w : J.inv.Z q) :
    (F.applyCycle w).val.val = F.f q (p+q) (Nat.add_comm q p) w.val.val := rfl

variable [Module.Finite K A]

def linear (i j : ℕ) (h : i+p = j) : Mor (J.terms.obj i) (J.terms.obj j) :=
  (((J.terms.obj i).equiv_iff (J.terms.obj j) (F.f i j h)).mp
    ((PointRep.equivariant_iff _ _ _).mp (F.equivariant i j h))).exists.choose

theorem linear_apply (h : i+p = j) (x : J.V i) : F.linear i j h x = F.f i j h x :=
  LinearMap.congr_fun ((((J.terms.obj i).equiv_iff (J.terms.obj j) (F.f i j h)).mp
    ((PointRep.equivariant_iff _ _ _).mp (F.equivariant i j h))).exists.choose_spec) x

theorem linear_chain (i j : ℕ) (h : i+p = j) (x : (J.terms.obj i).space) :
    J.terms.d j (F.linear i j h x) =
      F.linear (i+1) (j+1) ((Nat.succ_add i p).trans (congrArg Nat.succ h)) (J.terms.d i x) :=
  (congrArg (J.d j) (F.linear_apply h x)).trans
    ((F.chain i j h x).trans (F.linear_apply _ (J.d i x)).symm)

variable [CharP K 2]

def cycle : J.terms.model.cycles :=
  ⟨TermsFixed.pack J.terms p F.linear, (J.terms.model.chain_iff _ _).mpr
    (TermsFixed.pack_chain J.terms p F.linear F.linear_chain)⟩

theorem cycle_incl (h : i+p = j) (x : J.V i) :
    F.cycle.val (J.terms.inclusion i x) = J.terms.inclusion j (F.f i j h x) :=
  (TermsFixed.pack_incl J.terms p F.linear h x).trans
    (congrArg (J.terms.inclusion j) (F.linear_apply h x))

theorem cycle_lifts {z : J.inv.Z p} (e : F.Starts z) :
    TermsFixed.Lifts J.terms (J.forward.onZ p z) F.cycle :=
  ⟨TermsFixed.pack_degree J.terms p F.linear, (F.cycle_incl (Nat.zero_add p)
    (J.start 1)).trans (congrArg (J.terms.inclusion p) e)⟩

end Lift

variable [Module.Finite K A] [CharP K 2]

theorem lift_exists (z : J.inv.Z p) : ∃ F : J.Lift p, F.Starts z := by
  obtain ⟨T, hd, he⟩ := TermsFixed.lift_exists J.terms (J.forward.onZ p z)
  let g (i j : ℕ) : Mor (J.terms.obj i) (J.terms.obj j) :=
    (projection J.terms j).comp (T.val.comp (J.terms.terms.incl i))
  have e (i j : ℕ) (h : i+p = j) (x : J.V i) :
      J.terms.inclusion j (g i j x) = T.val (J.terms.inclusion i x) := by
    subst j
    exact incl_projection J.terms _ (hd i _ (J.terms.terms.incl_mem i x))
  have c (i j : ℕ) (h : i+p = j) (x : J.V i) :
      J.d j (g i j x) = g (i+1) (j+1) (J.d i x) := by
    apply J.terms.inclusion_injective (j+1)
    exact (J.terms.inclusion_d j _).symm.trans
      ((congrArg J.terms.model.d (e i j h x)).trans
        ((J.terms.model.closed T _).trans
          ((congrArg T.val (J.terms.inclusion_d i _)).trans
            (e (i+1) (j+1) ((Nat.succ_add i p).trans (congrArg Nat.succ h)) (J.d i x)).symm)))
  refine ⟨{ f i j _ := (g i j).restrictScalars K
            equivariant i j _ := (PointRep.equivariant_iff _ _ _).mpr
              (mor_intertwines (X := J.terms.obj i) (Y := J.terms.obj j) (g i j))
            chain := c }, ?_⟩
  exact J.terms.inclusion_injective p ((e 0 p (Nat.zero_add p) (J.start 1)).trans he)

end PointResolution

namespace First
variable [CharP K 2] [Algebra.FiniteType K A] (G : AffineGroup K A)
attribute [local instance] finite_first finite_dist
variable (J : PointResolution G.firstGroup)

theorem points_product (z : J.inv.Z p) (w : J.inv.Z q) (F : J.Lift p) (h : F.Starts z) :
    (pointsComparison G J (p+q) (J.inv.cls (p+q) (F.applyCycle w))).val =
      (pointsComparison G J p (J.inv.cls p z)).val * (pointsComparison G J q (J.inv.cls q w)).val :=
  toFirst_product G J.terms (J.forward.onZ p z) (J.forward.onZ q w)
    (J.forward.onZ (p+q) (F.applyCycle w)) F.cycle (F.cycle_lifts h)
    (F.cycle_incl (Nat.add_comm q p) w.val.val).symm

end First
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.PointResolution.lift_exists
#print axioms CharTwo.RatCoh.First.points_product
