import RatLadder

/-!
# Simultaneous representatives for a connecting-map calculation

The *same* chain map carries the augmentation cocycle and a cocycle
representing w to representatives of the two outputs.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.FiniteGroup Bar.Resolution
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [Module.Finite K A] {W X Y Z : Rep G} {p q i j : ℕ}

namespace Ladder

def onCycle (F : Ladder W X q) (h : i+q = j) (w : (cochains W).Z i) : (cochains X).Z j :=
  ⟨fixedMap (F.f i j h) w.val, LinearMap.mem_ker.mpr (Subtype.ext
    ((F.comm i j h w.val.val).trans (by
      have hw : step W i w.val.val = 0 := congrArg Subtype.val ((cochains W).closed w)
      rw [hw, map_zero]
      rfl)))⟩

theorem onCycle_val (F : Ladder W X q) (h : i+q = j) (w : (cochains W).Z i) :
    (F.onCycle h w).val.val = F.f i j h w.val.val := rfl

def base (G : AffineGroup K A) : (cochains (unitRep G)).Z 0 :=
  ⟨fixedMap (embed (unitRep G)) ⟨generator (Dual.augmentation G), unit_fixed G _⟩,
    LinearMap.mem_ker.mpr (Subtype.ext ((resolve (unitRep G)).dj _))⟩

theorem induced_base (v : fixed X) :
    (cochains X).cls 0 ((induced (fromFixed X v)).onCycle rfl (base G)) = degreeZero X v := by
  apply congrArg ((cochains X).cls 0)
  apply Subtype.ext
  apply Subtype.ext
  exact (embed_natural (fromFixed X v) (generator (Dual.augmentation G))).trans
    (congrArg (embed X) (fromFixed_one X v))

theorem induced_cls (f : Mor W X) (w : (cochains W).Z i) :
    (cochains X).cls i ((induced f).onCycle (j := i) rfl w) =
      (derived G).map i f ((cochains W).cls i w) := rfl

variable [CharP K 2]

theorem next_cls (s : Short X Y Z) (F : Ladder W Z q) (h : i+q = j)
    (w : (cochains W).Z i) :
    (cochains X).cls (j+1) ((F.next s).onCycle (congrArg Nat.succ h) w) =
      (derived G).conn j s ((cochains Z).cls j (F.onCycle h w)) := by
  symm
  apply (cochainSES s).delta_eq _ (y := fixedMap (F.B s i j h) w.val)
  · exact Subtype.ext (F.pB s h w.val.val)
  · apply Subtype.ext
    have hw : step W i w.val.val = 0 := congrArg Subtype.val ((cochains W).closed w)
    exact (F.nextMap_eq s h w.val.val).trans
      ((F.diff_apply s h w.val.val).trans (by rw [hw, map_zero, add_zero]; rfl))

/-- No choice of a chain lift is assumed in the connecting-map relation. -/
theorem simultaneous (w : (cochains (unitRep G)).Z p)
    {x : (derived G).V q X} {y : (derived G).V (p+q) X}
    (b : (Delta.invZero G).ByConnecting p ((cochains (unitRep G)).cls p w) q X x y) :
    ∃ F : Ladder (unitRep G) X q,
      (cochains X).cls q (F.onCycle (Nat.zero_add q) (base G)) = x ∧
      (cochains X).cls (p+q) (F.onCycle rfl w) = y := by
  induction b with
  | start X v =>
    exact ⟨induced (fromFixed X v), induced_base v, induced_cls _ w⟩
  | @next q X Y Z s x y _ ih =>
    obtain ⟨F, hx, hy⟩ := ih
    exact ⟨F.next s, (F.next_cls s (Nat.zero_add q) (base G)).trans
      (congrArg ((derived G).conn q s) hx),
      (F.next_cls s (j := p+q) rfl w).trans (congrArg ((derived G).conn (p+q) s) hy)⟩

end Ladder
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.Ladder.next_cls
#print axioms CharTwo.RatCoh.Ladder.simultaneous
