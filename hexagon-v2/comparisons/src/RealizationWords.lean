import RealizationStrings

/-! # A word model on the actual simple roots

A word records a sequence of raising operations. Its coordinate is the
coefficient at the empty word after those operations. Lowering is
determined recursively by the simple commutator relations.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {J : Type} {L : Type} [Field L]

abbrev Node (d : F.Data) := ↥(simpleRoots d.roots)
abbrev Words (d : F.Data) (J L : Type) := J → List (Node d) → L

theorem nodeRoot (i : Node d) : i.val ∈ d.roots := (mem_simpleRoots.mp i.property).1

variable (μ : J → F.P)

def wt (k : J) : List (Node d) → F.P
  | [] => μ k
  | i :: w => wt k w - i.val

def up (i : Node d) : Module.End L (Words d J L) where
  toFun x k w := x k (i :: w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diag (f : F.P → L) : Module.End L (Words d J L) where
  toFun x k w := f (wt μ k w) * x k w
  map_add' _ _ := funext fun _ => funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => mul_left_comm _ _ _

def toral (y : F.Y) : Module.End L (Words d J L) :=
  diag μ fun a => (Lattice.pair a y : L)

def downAt (i : Node d) (k : J) : List (Node d) → Module.Dual L (Words d J L)
  | [] => 0
  | j :: w => (downAt i k w).comp (up j) +
    (if j = i then ((LinearMap.proj w).comp (LinearMap.proj k)).comp (toral μ (d.coroot i.val))
     else 0)

def down (i : Node d) : Module.End L (Words d J L) where
  toFun x k w := downAt μ i k w x
  map_add' _ _ := funext fun k => funext fun w => map_add (downAt μ i k w) _ _
  map_smul' _ _ := funext fun k => funext fun w => map_smul (downAt μ i k w) _ _

theorem down_nil (i : Node d) (x : Words d J L) (k : J) : down μ i x k [] = 0 := rfl

theorem down_cons (i j : Node d) (x : Words d J L) (k : J) (w : List (Node d)) :
    down μ i x k (j :: w) = down μ i (up j x) k w +
      if j = i then toral μ (d.coroot i.val) x k w else 0 := by
  change downAt μ i k (j::w) x = _
  rw [downAt,LinearMap.add_apply]
  by_cases hj : j = i <;> simp only [hj,ite_true,ite_false] <;> rfl

theorem up_down (i j : Node d) :
    br (up j) (down μ i) = if j = i then toral (d := d) (L := L) μ (d.coroot i.val) else 0 := by
  apply LinearMap.ext
  intro x
  funext k w
  change down μ i x k (j::w) - down μ i (up j x) k w = _
  rw [down_cons,add_sub_cancel_left]
  split <;> rfl

theorem up_diag (i : Node d) (f : F.P → L) (x : Words d J L) :
    up i (diag μ f x) = diag μ (fun a => f (a - i.val)) (up i x) := rfl

theorem down_diag (i : Node d) (f : F.P → L) (x : Words d J L) (k : J) (w : List (Node d)) :
    down μ i (diag μ f x) k w = f (wt μ k w + i.val) * down μ i x k w := by
  induction w generalizing f x with
  | nil => rw [down_nil,down_nil,mul_zero]
  | cons j w ih =>
    rw [down_cons,down_cons,up_diag,ih,wt,mul_add,show wt μ k w + i.val - j.val =
      wt μ k w - j.val + i.val by abel]
    congr 1
    split
    · subst j
      rw [sub_add_cancel]
      exact mul_left_comm _ _ _
    rw [mul_zero]

theorem toral_down (i : Node d) (y : F.Y) :
    br (toral (L := L) (d := d) μ y) (down μ i) = (-(Lattice.pair i.val y : L)) • down (L := L) μ i := by
  apply LinearMap.ext
  intro x
  funext k w
  change (Lattice.pair (wt μ k w) y : L) * down μ i x k w -
    down μ i (diag μ (fun a => (Lattice.pair a y : L)) x) k w = _ * down μ i x k w
  rw [down_diag,add_pair,Int.cast_add]
  ring

theorem toral_up (i : Node d) (y : F.Y) :
    br (toral (L := L) (d := d) μ y) (up i) = (Lattice.pair i.val y : L) • (up i : Module.End L (Words d J L)) := by
  apply LinearMap.ext
  intro x
  funext k w
  change (Lattice.pair (wt μ k w) y : L) * x k (i::w) -
    (Lattice.pair (wt μ k (i::w)) y : L) * x k (i::w) = _ * x k (i::w)
  rw [wt,sub_pair,Int.cast_sub]
  ring

theorem own_down (i : Node d) :
    br (toral (L := L) (d := d) μ (d.coroot i.val)) (down μ i) = (-2 : L) • down (L := L) μ i := by
  rw [toral_down,(d.reflection i.val (nodeRoot i)).1,Int.cast_ofNat]

#print axioms up_down
#print axioms toral_down
#print axioms toral_up
end PhaseTwo.Manuscript.Forms.Construction
