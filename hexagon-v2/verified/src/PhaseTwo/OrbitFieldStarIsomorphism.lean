import PhaseTwo.OrbitFieldStarAction
import PhaseTwo.CartanStarNatural

/-! The face transports along any isomorphism carrying the defining ideal. -/
namespace PhaseTwo.OrbitFieldStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Highest CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open OrbitField OrbitFieldLabels Orbit
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 890000
variable {L A B : Type} [Field L] [IsAlgClosed L] [CharP L 2]
    [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
    [Algebra.FiniteType L A] [Algebra.FiniteType L B]
    {Y : AffineGroup L A} {Z : AffineGroup L B} {F : Y.Flag} {J : Z.Flag}
    {P : Finset F.P} {Q : Finset J.P} {d : F.Data} {b : J.Data}
    {x : Null Y} {y : Null Z} (r : Y.Reductive) (s : Z.Reductive)

theorem upper_witness (h : FaceConclusion.{0} r d P (lieAct r x) (lieU r x)) (a : F.P) :
    a ∈ face d P ↔ ∃ v : (Y.cupUntwist r.smooth).upperFixed F,
      v.val ∈ d.weight (Y.cupUntwist r.smooth).rep a ∧ lieU r x v.val ≠ 0 := by
  rw [witness h]
  constructor
  · rintro ⟨v,hv,hw,hn⟩
    exact ⟨⟨Untwist.of L Y.H v,(mem_cupUntwist_upperFixed r.smooth F _).mpr hv⟩,
      (mem_cupUntwist_weight r.smooth d a _).mpr hw,hn⟩
  rintro ⟨v,hw,hn⟩
  exact ⟨v.val.val,(mem_cupUntwist_upperFixed r.smooth F _).mp v.property,
    (mem_cupUntwist_weight r.smooth d a _).mp hw,hn⟩

variable (i : Y.Isomorphism Z)
    (h : ∀ v : Z.Cone, i.hom.pullN v ∈ coneIdeal x ↔ v ∈ coneIdeal y)

include h in
theorem iso_cup (v : Z.H) : cupL r x (i.bar v) = 0 ↔ cupL s y v = 0 := by
  rw [cupL_zero,cupL_zero,← coneIdeal_mem,← coneIdeal_mem,i.bar_apply,i.hom.evalH_natural,h]

include h in
theorem corrected_cup (F : Y.Flag) (J : Z.Flag) (v : Untwist L Z.H) :
    lieU r x ((i.adjusted s F J).barU v) = 0 ↔ lieU s y v = 0 := by
  let g := i.transporter s F J
  change cupL r x ((i.adjusted s F J).bar v.val) = 0 ↔ cupL s y v.val = 0
  rw [Isomorphism.bar_apply]
  change cupL r x (((conjugate g).comp i.hom).pullH v.val) = 0 ↔ _
  rw [Hom.pullH_comp,AlgHom.comp_apply,← i.bar_apply,iso_cup r s i h]
  change cupL s y (actH g v.val) = 0 ↔ _
  rw [← Z.cup_act,cupL_equiv]
  exact map_eq_zero_iff _ (Isomorphism.actEquiv _ g).injective

include h in
theorem iso_support
    (a : FaceConclusion.{0} r d P (lieAct r x) (lieU r x))
    (z : FaceConclusion.{0} s b Q (lieAct s y) (lieU s y)) (u : J.P) :
    i.pullWeights s F J u ∈ face d P ↔ u ∈ face b Q := by
  let k := i.adjusted s F J
  let c := i.matching s F J
  let f := k.bar_intertwines r s
  rw [upper_witness r a,upper_witness s z,(c.upperEquiv f).surjective.exists]
  apply exists_congr
  intro w
  exact and_congr (c.weight d b f u w.val) (not_congr (corrected_cup r s i h F J w.val))

end
end PhaseTwo.OrbitFieldStar
