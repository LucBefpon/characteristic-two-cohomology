import RealizationGenerators
import RealizationCyclic

/-! # An arbitrary highest module in the common word model

Project to the prescribed weight, normalize by the chosen highest vector,
then read all words in the positive simple differentials. This records
the weight of every nonzero coordinate on the original lattice.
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
open Construction (Node nodeRoot Words wt up down seed cyclic monomial diag Graded)
variable [IsAlgClosed L] {a c : F.P} {v x : M} (hv : Highest E V (e.wt a) v)

def topForm : Module.Dual L M :=
  (Module.Projective.exists_dual_eq_one L hv.nonzero).choose.comp ((E.split V).proj (e.wt a))

theorem top_eval : topForm e V hv v = 1 := by
  rw [topForm,LinearMap.comp_apply,(E.split V).proj_same hv.weight]
  exact (Module.Projective.exists_dual_eq_one L hv.nonzero).choose_spec

theorem top_vanish {b : D.P} (hne : e.wt a ≠ b) (hx : x ∈ E.weights.eig V.onPoints b) :
    topForm e V hv x = 0 := by
  rw [topForm,LinearMap.comp_apply,(E.split V).proj_other hne hx,map_zero]

include hv in
theorem no_higher (g : Geometry E) (i : Node d) (h : x ∈ E.weights.eig V.onPoints
    (e.wt a + e.wt i.val)) : x = 0 := by
  by_contra hn
  have hi := hv.maximal g.support.positive h hn
  have hp := g.support.positive _ ((e.positive _).mpr (nodeRoot i))
  rw [E.height_add] at hi
  omega

theorem top_lower (g : Geometry E) (i : Node d) (x : M) :
    topForm e V hv (lowering e P V i x) = 0 := by
  let s := E.split V
  rw [← s.sum_proj x,map_sum,map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases he : e.wt a = b + -e.wt i.val
  · have h : b = e.wt a + e.wt i.val := by rw [he];abel
    have hm := s.weight_proj b x
    rw [h] at hm ⊢
    rw [no_higher e V hv g i hm,map_zero,map_zero]
  exact top_vanish e V hv he (shift V (pinAt e P i).minus (s.weight_proj _ _))

def readAt : List (Node d) → Module.Dual L M
  | [] => topForm e V hv
  | i::w => (readAt w).comp (raising e P V i)

def reading : M →ₗ[L] Words d Unit L where
  toFun x _ w := readAt e P V hv w x
  map_add' x y := funext fun _ => funext fun w => map_add (readAt e P V hv w) x y
  map_smul' r x := funext fun _ => funext fun w => map_smul (readAt e P V hv w) r x

theorem read_up (i : Node d) (x : M) :
    reading e P V hv (raising e P V i x) = up i (reading e P V hv x) := rfl

theorem read_seed (g : Geometry E) : reading e P V hv v = seed () := by
  funext k w
  cases k
  cases w with
  | nil =>
    change topForm e V hv v = _
    rw [top_eval,seed,ite_eq_left ⟨rfl,rfl⟩]
  | cons i w =>
    have he := no_higher e V hv g i (shift V (pinAt e P i).plus hv.weight)
    change readAt e P V hv w (step V (pinAt e P i).plus v) = _
    rw [he,map_zero,seed,ite_eq_right (by simp)]

theorem read_support (hx : x ∈ E.weights.eig V.onPoints (e.wt c)) (w : List (Node d))
    (h : readAt e P V hv w x ≠ 0) : wt (fun _ : Unit => a) () w = c := by
  induction w generalizing c x with
  | nil =>
    apply e.wt.injective
    by_contra hn
    exact h (top_vanish e V hv hn hx)
  | cons i w ih =>
    have he : raising e P V i x ∈ E.weights.eig V.onPoints (e.wt (c+i.val)) := by
      rw [map_add]
      exact shift V (pinAt e P i).plus hx
    rw [wt,ih he h,add_sub_cancel_right]

theorem read_graded (hx : x ∈ E.weights.eig V.onPoints (e.wt c)) :
    Graded (fun _ : Unit => a) c (reading e P V hv x) := by
  intro f
  funext k w
  cases k
  change f (wt (fun _ : Unit => a) () w) * readAt e P V hv w x = f c * readAt e P V hv w x
  by_cases h : readAt e P V hv w x = 0
  · rw [h,mul_zero,mul_zero]
  rw [read_support e P V hv hx w h]

#print axioms read_seed
#print axioms read_graded
end PhaseTwo.Manuscript.Forms.Comparison
