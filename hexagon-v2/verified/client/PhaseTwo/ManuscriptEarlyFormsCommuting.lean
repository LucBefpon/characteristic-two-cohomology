import PhaseTwo.ManuscriptEarlyFormsMatch

/-! # Commuting lifts of the cascade reflections in the second group -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P} {m n : ℤ}

namespace Match
variable (e : Match d E) (P : Pins E)

def liftList (l : List d.cascade) : H.Point L := (l.map fun i => (e.member P i).n).prod
abbrev longest := e.liftList P d.order

variable [Infinite K] [Infinite L]
    (hs : d.RootSupport) (hu : E.RootSupport)
include hs hu

theorem comm_pp (i j : d.cascade) (h : i ≠ j) (x y : L) :
    Commute ((e.member P i).plus.u x) ((e.member P j).plus.u y) := by
  apply Parameter.commutes
  intro m n hm hn v hv
  exact e.no_mix hs hu i.property j.property (fun h' => h (Subtype.ext h'))
    (by omega : (m:ℤ) ≠ 0) (by omega : (n:ℤ) ≠ 0) hv

theorem comm_pm (i j : d.cascade) (h : i ≠ j) (x y : L) :
    Commute ((e.member P i).plus.u x) ((e.member P j).minus.u y) := by
  apply Parameter.commutes
  intro m n hm hn v hv
  rw [smul_neg,← neg_smul] at hv
  exact e.no_mix hs hu i.property j.property (fun h' => h (Subtype.ext h'))
    (by omega : (m:ℤ) ≠ 0) (by omega : -(n:ℤ) ≠ 0) hv

theorem comm_mm (i j : d.cascade) (h : i ≠ j) (x y : L) :
    Commute ((e.member P i).minus.u x) ((e.member P j).minus.u y) := by
  apply Parameter.commutes
  intro m n hm hn v hv
  rw [smul_neg,smul_neg,← neg_smul,← neg_smul] at hv
  exact e.no_mix hs hu i.property j.property (fun h' => h (Subtype.ext h'))
    (by omega : -(m:ℤ) ≠ 0) (by omega : -(n:ℤ) ≠ 0) hv

theorem comm (i j : d.cascade) (h : i ≠ j) :
    Commute (e.member P i).n (e.member P j).n := by
  have hp (x : L) : Commute (e.member P i).n ((e.member P j).plus.u x) := by
    rw [(e.member P i).word]
    exact ((e.comm_pp P hs hu i j h _ _).mul_left
      (e.comm_pm P hs hu j i h.symm _ _).symm).mul_left (e.comm_pp P hs hu i j h _ _)
  have hm (x : L) : Commute (e.member P i).n ((e.member P j).minus.u x) := by
    rw [(e.member P i).word]
    exact ((e.comm_pm P hs hu i j h _ _).mul_left
      (e.comm_mm P hs hu i j h _ _)).mul_left (e.comm_pm P hs hu i j h _ _)
  rw [(e.member P j).word]
  exact ((hp _).mul_right (hm _)).mul_right (hp _)

theorem square : e.longest P * e.longest P =
    (d.order.map fun i => D.T.τ (cocharacter (E.coroot (e.wt i.val)) (-1))).prod := by
  let f := fun i => (e.member P i).n
  have h := OrderedProduct.mul (f := f) (g := f) (d.ordered_nodup d.ordered) (e.comm P hs hu)
  simp only [f,Pin.square] at h
  exact h.symm

end Match

end
end PhaseTwo.Manuscript.Forms
