import RealizationCommonModel

/-! # Matching irreducibles on all pinned words -/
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
variable {C : Type} [CommRing C] [Algebra L C] {H' : AffineGroup L C}
  {D' : H'.Flag} {E' : D'.Data} (e' : Match d E') (P' : Pins E')
variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]
  [Algebra.FiniteType L C] [IsDomain C] (g : Geometry E) (g' : Geometry E')
variable {M : Type} [AddCommGroup M] [Module L M] (V : H.Representation M)
variable {N : Type} [AddCommGroup N] [Module L N] (W : H'.Representation N)
variable {a : F.P} {v : M} {w : N} (hv : Highest E V (e.wt a) v)
  (hs : SimpleAction V.onPoints) (hw : Highest E' W (e'.wt a) w)
  (ht : SimpleAction W.onPoints)
include g g' hv hs hw ht

theorem compare_words : ∃ u : M ≃ₗ[L] N, u v = w ∧
    ∀ (z : List (Letter d L)) (x : M),
      u (V.onPoints (word e P z) x) = W.onPoints (word e' P' z) (u x) := by
  let r := commonModel e P V hv g hs
  let s := commonModel e' P' W hw g' ht
  let u := r.trans s.symm
  have he (x : M) : reading e' P' W hw (u x) = reading e P V hv x :=
    congrArg Subtype.val (s.apply_symm_apply (r x))
  have hi := read_injective e' P' W hw g' ht
  refine ⟨u,hi ?_,?_⟩
  · rw [he,read_seed e P V hv g,read_seed e' P' W hw g']
  have hl (c : Letter d L) (x : M) :
      u (V.onPoints (letter e P c) x) = W.onPoints (letter e' P' c) (u x) := by
    cases c with
    | torus t =>
      apply hi
      rw [he,letter,letter,read_torus,read_torus,he]
    | pos i z =>
      refine flow_map V W g.separating g'.separating (pinAt e P i).plus
        (pinAt e' P' i).plus u.toLinearMap ?_ z x
      intro y
      change u (raising e P V i y) = raising e' P' W i (u y)
      apply hi
      rw [he,read_up,read_up,he]
    | neg i z =>
      refine flow_map V W g.separating g'.separating (pinAt e P i).minus
        (pinAt e' P' i).minus u.toLinearMap ?_ z x
      intro y
      change u (lowering e P V i y) = lowering e' P' W i (u y)
      apply hi
      rw [he,read_down e P V hv g,read_down e' P' W hw g',he]
  intro z x
  induction z with
  | nil => rw [word,word,map_one,map_one,one_apply_eq_self,one_apply_eq_self]
  | cons c z ih =>
    rw [word,word,map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hl,ih]

#print axioms compare_words
end PhaseTwo.Manuscript.Forms.Comparison
