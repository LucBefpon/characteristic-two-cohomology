import PhaseTwo.RepCFaceAction

/-!
# The scheme upper invariants of the untwisted quotients

Use the ambient normalization of highest vectors. Restriction then deletes precisely
the coefficients off the face. Both invariant spaces are those of the full upper
group scheme, and each weight is tested over arbitrary coefficient algebras.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {J : Finset F.P} {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {f : B →ₐ[K] C}

open AddMonoidAlgebra

theorem highest_projection (u : d.UpperIso X) (w : X.upperFixed F) (i : d.Λ) :
    (d.split X.rep).proj i.val w.val = (u.equiv w).coeff i • (highestVec u i).val := by
  obtain ⟨p,rfl⟩ := u.equiv.symm.surjective w
  rw [AlgEquiv.apply_symm_apply]
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,Subalgebra.coe_zero,map_zero,coeff_zero,Finsupp.zero_apply,zero_smul]
  | add p q hp hq =>
    rw [map_add,Subalgebra.coe_add,map_add,hp,hq,coeff_add,Finsupp.add_apply,add_smul]
  | single j c =>
    have h : u.equiv.symm (single j c) = c • highestVec u j := by
      rw [highestVec,← map_smul,smul_single,smul_eq_mul,mul_one]
    rw [h,Subalgebra.coe_smul,map_smul,coeff_single]
    by_cases e : i = j
    · subst j
      rw [(d.split X.rep).proj_same (highestVec_weight u i),Finsupp.single_eq_same]
    rw [(d.split X.rep).proj_other (fun t => e (Subtype.ext t)) (highestVec_weight u j),
      Finsupp.single_eq_of_ne e,smul_zero,zero_smul]

theorem highest_restriction (u : d.UpperIso X) (he : PointEquivariant X Y f)
    (hf : ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ CharTwo.Extension.FaceData.face d J)
    {w : X.upperFixed F} {p : AddMonoidAlgebra K (CharTwo.Extension.FaceData.face d J)}
    (hp : (upperMap u J he p).val = f w.val)
    (i : CharTwo.Extension.FaceData.face d J) :
    p.coeff i = (u.equiv w).coeff (faceToΛ d J i) := by
  have hn : f (highestVec u (faceToΛ d J i)).val ≠ 0 := (hf _).mpr i.property
  apply smul_left_injective K hn
  dsimp only
  rw [← upperMap_projection u he i p,hp,← map_smul,← highest_projection]
  exact (he.map_proj (d := d) i.val w.val).symm

end PhaseTwo.Rep
