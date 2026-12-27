import PhaseTwo.ManuscriptVolumeRootSpan
import PhaseTwo.OrbitFieldStabilizerModel

/-!
# Coordinate functions with unit Jacobian at the identity
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open CharTwo.Vertex CharTwo.Highest CharTwo.Extension
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart Module
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

variable {I : Type} [Fintype I] {v : I → G.lie}
open CharTwo.Local.Jet _root_.PhaseTwo.OrbitFieldStabilizer

omit [IsAlgClosed K] in
theorem dual_forms {z : I → G.lie} (hi : LinearIndependent K z) :
    ∃ a : I → A, (Matrix.of fun i j => (z j).val.lin (a i)) = (1 : Matrix I I K) := by
  let f := Fintype.linearCombination K z
  obtain ⟨u,hu⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi.fintypeLinearCombination_injective)
  choose a ha using fun i : I => G.jetCovector_surjective ((LinearMap.proj i).comp u)
  refine ⟨a,?_⟩
  ext i j
  change G.jetCovector (a i) (z j) = _
  rw [ha,LinearMap.comp_apply,LinearMap.proj_apply]
  have he : u (z j) = Pi.single j (1:K) := by
    have he' := LinearMap.congr_fun hu (Pi.single j 1)
    rw [LinearMap.comp_apply,LinearMap.id_apply] at he'
    dsimp only [f] at he'
    rwa [Fintype.linearCombination_apply_single,one_smul] at he'
  rw [he,Matrix.one_apply,Pi.single_apply]

abbrev S (red : G.Reductive) (y : Null G) := DefectGood.model (lieAct red y) (atRep y.property)

theorem S_eq (red : G.Reductive) (y : Null G) :
    S red y = stationary (stab red y) (G.model.ad y.val).ker := by
  let m := cone_model red.smooth y.property
  unfold S DefectGood.model lieAct
  rw [m.stabilizer,OrbitFieldStabilizer.model_kernel m,coneDifferential_ker]

def form (red : G.Reductive) (y : Null G) (a : A) : S red y :=
  DefectGood.inclusion (lieAct red y) (atRep y.property) red.smooth
    (quotient y.property (G.polyD.restrict (G.linearJet a)))

theorem form_val (red : G.Reductive) (y : Null G) (a : A) :
    (form red y a).val = (G.coneAction red.smooth).orbitAt (coneEval y.val y.property)
      (G.polyD.restrict (G.linearJet a)) :=
  DFunLike.congr_fun (model_compare (cone_model red.smooth y.property)) _

theorem linear_test (red : G.Reductive) (y : Null G) (hd : Frame (G.model.ad y.val) v) :
    ∃ a : I → A, G.ε (jac v (fun i => form red y (a i))) = 1 := by
  let := G.finite_lie
  obtain ⟨a,ha⟩ := dual_forms hd.indep
  refine ⟨a,?_⟩
  rw [at_one (G.separating_of_smooth red.smooth)]
  suffices (Matrix.of fun i j => (v j).val.lin (form red y (a i)).val) = (1 : Matrix I I K) by
    rw [this,Matrix.det_one]
  rw [← ha]
  ext i j
  rw [Matrix.of_apply,Matrix.of_apply,form_val,← Cartier.tangent_inv,
    ← AlgebraAction.orbitDifferential_inverse,coneDifferential_linear]
  rfl

end
end PhaseTwo.ManuscriptVolume
