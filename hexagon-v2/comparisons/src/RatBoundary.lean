import RatSimultaneous

/-!
# The connecting map as a chain map of the actual resolutions

For each short exact sequence, we also construct the first square of
its Yoneda comparison. This fixes the normalization at the augmentation
and not merely the isomorphism type of the cohomology groups.
-/

noncomputable section
namespace CharTwo.RatCoh.Short
open Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Module.Finite K A] [CharP K 2] {X M Y : Rep G} (s : Short X M Y) {n : ℕ}

abbrev entry (V : Rep G) : Mor V (Term V 0) := embed V

def boundary : Ladder Y X 1 :=
  (Ladder.induced (LinearMap.id : Mor Y Y)).next s

def boundaryCycle (z : (cochains Y).Z n) : (cochains X).Z (n+1) :=
  s.boundary.onCycle rfl z

theorem boundary_cls (z : (cochains Y).Z n) :
    (cochains X).cls (n+1) (s.boundaryCycle z) =
      (derived G).conn n s ((cochains Y).cls n z) := by
  have e := Ladder.induced_cls (LinearMap.id : Mor Y Y) z
  rw [(derived G).map_id] at e
  exact (Ladder.next_cls s (Ladder.induced (LinearMap.id : Mor Y Y))
    (j := n) rfl z).trans (congrArg ((derived G).conn n s) e)

def sigma : Mor (Term Y 0) (Term M 0) :=
  (Ladder.induced (LinearMap.id : Mor Y Y)).B s 0 0 rfl

omit [CharP K 2] in
theorem sigma_proj (x : (Term Y 0).space) : onTerm s.p 0 (s.sigma x) = x := by
  refine (Ladder.pB s (Ladder.induced (LinearMap.id : Mor Y Y)) (j := 0) rfl x).trans ?_
  exact LinearMap.congr_fun (Emap_id Y) x

theorem boundary_embed (y : Y.space) :
    onTerm s.i 1 (s.boundary.f 0 1 rfl (entry Y y)) =
      step M 0 (s.sigma (entry Y y)) := by
  let F := Ladder.induced (LinearMap.id : Mor Y Y)
  have hz : step Y 0 (entry Y y) = 0 := (resolve Y).dj y
  exact (F.nextMap_eq s (i := 0) (j := 0) rfl (entry Y y)).trans
    ((F.diff_apply s (i := 0) (j := 0) rfl (entry Y y)).trans
      (by rw [hz, map_zero, add_zero]; rfl))

def correction : Mor M (Term M 0) :=
  entry M + s.sigma.comp ((entry Y).comp s.p)

theorem correction_ker (m : M.space) : onTerm s.p 0 (s.correction m) = 0 := by
  change onTerm s.p 0 (entry M m + s.sigma (entry Y (s.p m))) = 0
  rw [map_add, s.sigma_proj]
  have e : onTerm s.p 0 (entry M m) = entry Y (s.p m) := embed_natural _ _
  rw [e]
  exact Bar.Resolution.add_self (K := K) _

def middle : Mor M (Term X 0) :=
  ((termShort s 0).factor s.correction s.correction_ker).choose

theorem middle_eq (m : M.space) :
    onTerm s.i 0 (s.middle m) = entry M m + s.sigma (entry Y (s.p m)) :=
  ((termShort s 0).factor s.correction s.correction_ker).choose_spec m

theorem middle_i (x : X.space) : s.middle (s.i x) = entry X x := by
  apply (termShort s 0).mono
  refine (s.middle_eq _).trans ?_
  rw [s.pi, map_zero, map_zero, add_zero]
  exact (embed_natural s.i x).symm

theorem middle_d (m : M.space) :
    step X 0 (s.middle m) = s.boundary.f 0 1 rfl (entry Y (s.p m)) := by
  apply (termShort s 1).mono
  refine (step_natural s.i 0 (s.middle m)).symm.trans ?_
  have hz : step M 0 (entry M m) = 0 := (resolve M).dj m
  have e := congrArg (step M 0) (s.middle_eq m)
  rw [map_add, hz, zero_add (step M 0 _)] at e
  exact e.trans (s.boundary_embed (s.p m)).symm

end CharTwo.RatCoh.Short

#print axioms CharTwo.RatCoh.Short.boundary_cls
#print axioms CharTwo.RatCoh.Short.middle_d
