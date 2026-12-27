import PhaseTwo.OrbitFieldStarEvaluation

/-! A weight survives exactly when its doubled highest line has nonzero restriction. -/
namespace PhaseTwo.OrbitFieldStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Highest CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open OrbitField OrbitFieldLabels Orbit
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 890000
variable {L A : Type} [Field L] [IsAlgClosed L] [CharP L 2]
    [CommRing A] [Algebra L A] [Algebra.FiniteType L A] {Y : AffineGroup L A}
    {r : Y.Reductive} {F : Y.Flag} {d : F.Data} {J : Finset F.P} {x : Null Y}

omit [IsAlgClosed L] [CharP L 2] in
theorem smul_vanish {B C : Type} [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    (f : B →ₐ[L] C) (c : L) {b : B} (h : f b = 0) : f (c • b) = 0 := by
  rw [map_smul,h,smul_zero]

theorem witness (t : FaceConclusion.{0} r d J (lieAct r x) (lieU r x)) (a : F.P) :
    a ∈ face d J ↔ ∃ v : Y.H, v ∈ Y.cupAction.upperFixed F ∧
      v ∈ d.weight Y.cupAction.rep (a+a) ∧ cupL r x v ≠ 0 := by
  obtain ⟨u⟩ := (CharTwo.theoremB L Y r F d).cohomology_weights.upper
  constructor
  · intro ha
    let i : d.Λ := ⟨a,(face_le_Λ d J ha)⟩
    let y := highestVec u i
    exact ⟨y.val.val,(mem_cupUntwist_upperFixed r.smooth F y.val).mp y.property,
      (mem_cupUntwist_weight r.smooth d i.val y.val).mp (highestVec_weight u i),
      (t.survives u i).mpr ha⟩
  rintro ⟨v,hv,hw,hn⟩
  let y : (Y.cupUntwist r.smooth).upperFixed F :=
    ⟨Untwist.of L Y.H v,(mem_cupUntwist_upperFixed r.smooth F _).mpr hv⟩
  have hy : y.val ∈ d.weight (Y.cupUntwist r.smooth).rep a :=
    (mem_cupUntwist_weight r.smooth d a y.val).mpr hw
  have hs : lieU r x y.val ≠ 0 := hn
  let i : d.Λ := ⟨a,upperFixed_weight_mem_Λ u hy (fun h => hs (by rw [h,map_zero]))⟩
  apply (t.survives u i).mp
  change lieU r x (highestVec u i).val ≠ 0
  intro he
  apply hs
  rw [upperFixed_eq_smul_highestVec u (lam := i) (x := y) hy,Subalgebra.coe_smul]
  exact smul_vanish (lieU r x) _ he

end
end PhaseTwo.OrbitFieldStar
