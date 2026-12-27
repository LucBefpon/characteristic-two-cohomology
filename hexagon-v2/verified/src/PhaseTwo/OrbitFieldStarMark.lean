import PhaseTwo.OrbitFieldStarTranslate
import PhaseTwo.OrbitGroundFaceAlign
import PhaseTwo.RepCFaceOrder

/-! The simple-root set attached to a geometric orbit determines the entire closure order. -/
namespace PhaseTwo.OrbitFieldStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Highest CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open OrbitField OrbitFieldLabels Orbit
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 890000
variable {K A L : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType K A]
    (red : G.Reductive)
variable {F : (G.extendField L).Flag} (d : F.Data)
open OrbitGroundFace

def Records (I : coneClosures (red.extendField L)) (P : Finset F.P) : Prop :=
  OppositionStable d P ∧ ∃ x : Null (G.extendField L), I.val = coneIdeal x ∧
    FaceConclusion.{0} (red.extendField L) d P (lieAct (red.extendField L) x)
      (lieU (red.extendField L) x)

theorem records (I : coneClosures (red.extendField L)) : ∃ P, Records red d I P := by
  have m := SplitField.separably_closed (L := AlgebraicClosure L) (red.extendField L)
  obtain ⟨p,hp⟩ := (cone_split m).mp I.property
  obtain ⟨x,rfl⟩ := (LineField.nullPoints (G.extendField L)).surjective p
  obtain ⟨P,⟨hs,hl,_⟩,_⟩ := paired_face.{0} (red.extendField L) d x
  exact ⟨P,hs,x,hp.trans (cone_eq red.smooth x).symm,hl⟩

variable {red d} {I J : coneClosures (red.extendField L)} {P Q : Finset F.P}

theorem Records.order (h : Records red d I P) (k : Records red d J Q) :
    I ≤ J ↔ P ⊆ Q := by
  obtain ⟨hp,x,hx,tx⟩ := h
  obtain ⟨hq,y,hy,ty⟩ := k
  change I.val ≤ J.val ↔ P ⊆ Q
  rw [hx,hy,Rep.face_order (red.extendField L) tx ty]
  constructor
  · intro e b hb
    exact (detected (red.extendField L) d hq b).mpr
      ⟨hp.1 hb,fun _ ha => (e ha).2 b hb⟩
  exact fun e _ ha => ⟨ha.1,fun _ hb => ha.2 _ (e hb)⟩

theorem Records.unique (h : Records red d I P) (k : Records red d I Q) : P = Q :=
  Finset.Subset.antisymm ((h.order k).mp le_rfl) ((k.order h).mp le_rfl)

variable (red d)

def mark : coneClosures (red.extendField L) ↪o Finset F.P where
  toFun I := (records red d I).choose
  inj' := by
    intro I J h
    have hi := (records red d I).choose_spec
    have hj := (records red d J).choose_spec
    exact le_antisymm ((hi.order hj).mpr h.le) ((hj.order hi).mpr h.ge)
  map_rel_iff' := fun {I J} =>
    ((records red d I).choose_spec.order (records red d J).choose_spec).symm

theorem mark_spec (I : coneClosures (red.extendField L)) : Records red d I (mark red d I) :=
  (records red d I).choose_spec

theorem mark_order (I J : coneClosures (red.extendField L)) :
    I ≤ J ↔ mark red d I ⊆ mark red d J :=
  (mark_spec red d I).order (mark_spec red d J)

end
end PhaseTwo.OrbitFieldStar
