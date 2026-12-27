import PhaseTwo.ManuscriptVolumeRootCoordinate
import PhaseTwo.ManuscriptVolumeRootBlocks

/-!
# Scaling a test tuple and its determinant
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

open _root_.PhaseTwo.OrbitFieldStabilizer CharTwo.ExtensionA204.FaceAndDoubleRees
open Module CharTwo.Symbol
variable [CharP K 2] [Algebra.FiniteType K A]
    {red : G.Reductive} {y : Null G} {u : G.Point K} {c : Kˣ}

variable {I : Type} [Fintype I] {v : I → G.lie}

theorem form_eval (red : G.Reductive) (y : Null G) (a : A) (g : G.Point K) :
    g.eval (form red y a).val = G.jetCovector a (localAd g y.val) := by
  change g.eval (regular red y (G.polyD.restrict (G.linearJet a))).val = _
  rw [regular_eval,coneEval_poly,G.linearJet_apply,Restricted.atVector_linear]

theorem scale_form (red : G.Reductive) (y : Null G) (c : Kˣ) (a : A) :
    scale red y c (form red y a) = (c:K) • form red y a := by
  obtain ⟨u,hu⟩ := scalable red y.property c
  apply Subtype.ext
  rw [scale_right red hu]
  apply G.separating_of_smooth red.smooth
  intro g
  have h : g.eval (G.rightPull u (form red y a).val) = (g*u).eval (form red y a).val :=
    G.regular_right _ _ _
  change _ = g.eval ((c:K) • (form red y a).val)
  rw [h,form_eval,map_smul,form_eval,localAd_mul,hu,map_smul,map_smul]

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem det_right {C : Submodule K G.lie} {H : Subgroup (G.Point K)}
    {M : Matrix I I K} (hM : Represents C v (localAd u ∘ v) M)
    {x : I → stationary H C} {k : K} (hx : ∀ i, G.rightPull u (x i).val = k • (x i).val) :
    G.rightPull u (jac v x) = (k ^ Fintype.card I * volumeDet M) • jac v x := by
  rw [translate,mul_smul,volumeDet,← hM.det]
  have he : (Matrix.of fun i j => field G (localAd u (v j)) (G.rightPull u (x i).val)) =
      k • gradient (coordinates H C (localAd u ∘ v)) x := by
    ext i j
    rw [Matrix.of_apply,hx,map_smul]
    rfl
  rw [he,Matrix.det_smul_of_tower]

theorem rotate (red : G.Reductive) (hu : localAd u y.val = (c:K) • y.val)
    {M : Matrix I I K} (hM : Represents (G.model.ad y.val).ker v (localAd u ∘ v) M)
    (a : I → A) (hj : jac v (fun i => form red y (a i)) ∈ S red y) :
    let b : S red y := ⟨jac v (fun i => form red y (a i)),hj⟩
    scale red y c b = ((c:K) ^ Fintype.card I * volumeDet M) • b := by
  intro b
  apply Subtype.ext
  rw [scale_right red hu]
  have hM' : Represents ((lieAct red y).orbitDifferential (atRep y.property)).ker v
      (localAd u ∘ v) M := by
    unfold lieAct
    rw [OrbitFieldStabilizer.model_kernel (cone_model red.smooth y.property),coneDifferential_ker]
    exact hM
  exact det_right hM' (x := fun i => form red y (a i)) (fun i =>
    (scale_right red hu _).symm.trans (congrArg Subtype.val (scale_form red y c (a i))))

end
end PhaseTwo.ManuscriptVolume
