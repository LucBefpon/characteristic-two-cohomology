import PhaseTwo.OrbitGroundFaceSplitSupport
import PhaseTwo.OrbitGroundFaceGeoRead
import PhaseTwo.OrbitGroundFaceStrict
import PhaseTwo.OrbitFieldFace

/-! # The graded kernel in any split chart over a field of definition -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceCartan
open Orbit FrobeniusAction HeightField HeightGraded CohomologyHeight
open CharTwo.Extension.FaceData
variable [CharP K 2] [Algebra.FiniteType K A]
open OrbitField
variable {red : G.Reductive}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)
open GroundSection WeightBlock
variable {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : UpperField.Matches F σ)
    (p : GroundSection.Isomorphism d (barActions red).grTwist (BarH red).grade (Bdegree red))
    {P : Finset F.P} (h : OrbitField.Face.{0} f d P)


theorem coneDegree_geom (q : ℕ) :
    extendSpace (cone_geom c).extends_theta (coneDegree c q) = geoDegree (red.extendField L) x q :=
  symbols_base (cone_geom c) (c.polynomial_base q)

omit [CharP K 2] [CharP L 2] [IsAlgClosed L] in
theorem recover_rows {C U : Type} [CommRing C] [Algebra L C] {j : B →+* C}
    (w : Scalar.Extends K L j) {a : B} {b : C} (he : b = j a)
    {D : ℕ → Submodule K B} {S : ℕ → Submodule L C}
    (hd : ∀ q, extendSpace w (D q) = S q)
    {P Z T : U → Prop} {R : U → ℕ → Prop} (hv : ∀ i, Z i ↔ T i)
    (hz : (b = 0 ↔ ∀ i, P i → Z i) ∧ (∀ q : ℕ, b ∈ S q ↔ ∀ i, P i → R i q → Z i)) :
    (a = 0 ↔ ∀ i, P i → T i) ∧ (∀ q : ℕ, a ∈ D q ↔ ∀ i, P i → R i q → T i) := by
  subst b
  constructor
  · exact (map_eq_zero_iff _ w.injective).symm.trans
      (hz.1.trans (forall_congr' fun i => forall_congr' fun _ => hv i))
  intro q
  rw [← mem_ground_extend w,hd]
  exact (hz.2 q).trans (forall_congr' fun i =>
    forall_congr' fun _ => forall_congr' fun _ => hv i)

include hs h in
theorem split_read (a : (BarH red).Gr) :
    (barArrow f.cone a = 0 ↔
      ∀ i : d.Λ, i.val ∈ face d P → project p i a = 0) ∧
    (∀ q : ℕ, barArrow f.cone a ∈ coneDegree f.cone q ↔
      ∀ i : d.Λ, i.val ∈ face d P → d.degree i.val ≠ q → project p i a = 0) := by
  let r := red.extendField L
  let v := (Classical.choice (triple_exists r d)).bar
  have hz := geo_read r d x v (hj := h.stable) (hl := h.cone) (hg := h.group)
    ((BarH_base red L).theta a)
  exact recover_rows (P := fun i : d.Λ => i.val ∈ face d P)
    (R := fun i q => d.degree i.val ≠ q)
    (Z := fun i => (v.equiv (Untwist.of L _ ((BarH_base red L).theta a))).val.coeff i = 0)
    (T := fun i => project p i a = 0) (cone_geom f.cone).extends_theta
    (barArrow_scalar f.cone a) (coneDegree_geom f.cone)
    (fun i => (geometric_support red hs p v i a).symm) hz

end
end PhaseTwo.OrbitGroundFace
