import PhaseTwo.OrbitMaps

/-!
# Highest sections for the two restrictions

A representative with a dense Borel orbit and the torus detection
property exists in every orbit. Its face determines the kernel torus.
Highest-vector lifting at that representative transports to the two
actual quotients by their common kernel.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Lattice
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}

set_option synthInstance.maxHeartbeats 160000 in
theorem lift_detected (red : G.Reductive) (d : F.Data) (x : Null G)
    (hb : BorelDenseAt red.smooth F x.property) (ht : TorusDetected red.smooth d x.property) :
    HaboushPowerLift d (G.cupUntwist red.smooth) (firstUntwist (lieAct red x) red.smooth)
      (lieU red x) := by
  let := coord_domain red x
  obtain ⟨J,hJ,hf,_⟩ := covered_of_detected red d x.property (Rep.scalable red x.property) hb ht
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  have hface : ∀ i : d.Λ, i ∈ survivingWeights u (lieU red x) ↔ i.val ∈ face d J := hf u
  have hT : ∀ t ∈ torusFaceKernel d J,
      F.T.τ t ∈ (lieAct red x).stabilizer (atRep x.property) := by
    intro t hmem
    apply (closure_stabilizer red.smooth x.property _).mpr
    apply ht t
    intro a v hw hn
    have hv : lieU red x v.val ≠ 0 := by
      intro hz
      have he := congrArg (fun z : Untwist K (lieRing red x) => atRep x.property z.val.val) hz
      exact hn (he.trans (map_zero (atRep x.property)))
    let i : d.Λ := ⟨a,upperFixed_weight_mem_Λ u hw (fun h => hv (by rw [h,map_zero]))⟩
    have hi : i ∈ survivingWeights u (lieU red x) := by
      change lieU red x (highestVec u i).val ≠ 0
      intro hz
      apply hv
      rw [upperFixed_eq_smul_highestVec u (lam := i) (x := v) hw,Subalgebra.coe_smul,
        map_smul,hz,smul_zero]
    exact (character_eq_one_on_torusFaceKernel_iff J a).mpr
      (face_subset_faceLattice d J ((hface i).mp hi)) t hmem
  obtain ⟨h,hd,exp,_⟩ := reductive_root_hypotheses d red
  let δ : face d J := ⟨deltaFace d J,(deltaFace_mem_face h hd (h.opposes exp) hJ).1⟩
  let i := faceToΛ d J δ
  have hδ : DeltaSurvives d J (G.cupUntwist red.smooth) (lieU red x) :=
    ⟨highestVec u i,highestVec_weight u i,(hface i).mpr δ.property⟩
  exact (open_lift_and_face red hJ u (lieU_equiv red x) (closure_borel hb) hT hδ).1

theorem lift_lie (red : G.Reductive) (d : F.Data) (x : Null G) :
    HaboushPowerLift d (G.cupUntwist red.smooth) (firstUntwist (lieAct red x) red.smooth)
      (lieU red x) := by
  obtain ⟨g,hb,ht⟩ := Rep.exists_detected red d x
  exact lift_quotients (lieU_surj red x) (lieU_surj red (tr x g)) (lieU_equiv red x)
    (lieU_equiv red (tr x g)) (untwist_tr red x g) (lift_detected red d (tr x g) hb ht)

theorem lift_group (red : G.Reductive) (d : F.Data) (x : Null G) :
    HaboushPowerLift d (G.cupUntwist red.smooth)
      (firstUntwist (groupAction red x) red.smooth) (groupU red x) :=
  lift_quotients (groupU_surj red x) (lieU_surj red x) (groupU_equiv red x)
    (lieU_equiv red x) (fun b => (untwist_ker red x b).symm) (lift_lie red d x)

end
end PhaseTwo.Orbit
