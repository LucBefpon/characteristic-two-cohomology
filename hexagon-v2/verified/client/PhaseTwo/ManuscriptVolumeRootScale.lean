import PhaseTwo.ManuscriptVolumeRootLinear
import PhaseTwo.DefectGoodTransport
import PhaseTwo.RepCommon

/-!
# Ordinary dilation on the normalization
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

theorem matching (red : G.Reductive) (hu : localAd u y.val = (c : K) • y.val) :
    DefectGood.Matches u ((lieAct red y).stabilizer (atRep y.property))
      ((lieAct red y).orbitDifferential (atRep y.property)).ker
      ((lieAct red y).stabilizer (atRep y.property))
      ((lieAct red y).orbitDifferential (atRep y.property)).ker := by
  let m := cone_model red.smooth y.property
  unfold lieAct
  rw [m.stabilizer,OrbitFieldStabilizer.model_kernel m,coneDifferential_ker]
  constructor
  · intro g
    rw [mem_cone_stabilizer_iff,mem_cone_stabilizer_iff]
    have he : localAd u (localAd (u⁻¹*g*u) y.val) = localAd u y.val ↔
        localAd (u⁻¹*g*u) y.val = y.val := (localAdEquiv u).injective.eq_iff
    rw [← localAd_mul,← mul_assoc u (u⁻¹*g) u,mul_inv_cancel_left,localAd_mul,hu,map_smul,
      (smul_right_injective G.lie c.ne_zero).eq_iff] at he
    exact he
  intro v
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  have he := (localAdEquiv u).map_eq_zero_iff
    (x := G.model.ad y.val (localAd u⁻¹ v))
  change localAd u (G.model.ad y.val (localAd u⁻¹ v)) = 0 ↔ _ at he
  rw [← localAd_ad,← localAd_mul,mul_inv_cancel,localAd_one,hu,G.model.ad_symm,
    map_smul,G.model.ad_symm,smul_eq_zero,or_iff_right c.ne_zero] at he
  exact he

def scale (red : G.Reductive) (y : Null G) (c : Kˣ) : S red y ≃ₐ[K] S red y :=
  (matching red (scalable red y.property c).choose_spec).equiv

def regular (red : G.Reductive) (y : Null G) : G.Cone →ₐ[K] S red y :=
  (DefectGood.inclusion (lieAct red y) (atRep y.property) red.smooth).comp (quotient y.property)

theorem regular_eval (red : G.Reductive) (y : Null G) (g : G.Point K) (a : G.Cone) :
    g.eval (regular red y a).val = coneEval (localAd g y.val)
      (by rw [localAd_sq,y.property,map_zero]) a := by
  have he : (regular red y a).val =
      (G.coneAction red.smooth).orbitAt (coneEval y.val y.property) a :=
    DFunLike.congr_fun (model_compare (cone_model red.smooth y.property)) a
  rw [he,orbitAt_eval,coneEval_translate red.smooth y.val y.property g _ rfl]
  rfl

theorem regular_pull (red : G.Reductive) (hu : localAd u y.val = (c : K) • y.val) (a : G.Cone) :
    G.rightPull u (regular red y a).val = (regular red y (coneDilation G c a)).val := by
  apply G.separating_of_smooth red.smooth
  intro g
  have h : g.eval (G.rightPull u (regular red y a).val) = (g*u).eval (regular red y a).val :=
    G.regular_right _ _ _
  rw [h,regular_eval,regular_eval,← coneEval_smul]
  congr 2
  rw [localAd_mul,hu,map_smul]

end
end PhaseTwo.ManuscriptVolume
