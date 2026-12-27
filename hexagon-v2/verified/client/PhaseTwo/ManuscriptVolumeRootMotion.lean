import PhaseTwo.ManuscriptVolumeRootGenerator
import PhaseTwo.ManuscriptVolumeEquivalence

/-!
# Moving a graded generator around the orbit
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

variable {x : Null G}

theorem motion (red : G.Reductive) (hu : localAd u y.val = x.val) :
    DefectGood.Matches u ((lieAct red y).stabilizer (atRep y.property))
      ((lieAct red y).orbitDifferential (atRep y.property)).ker
      ((lieAct red x).stabilizer (atRep x.property))
      ((lieAct red x).orbitDifferential (atRep x.property)).ker := by
  let m := cone_model red.smooth y.property
  let m' := cone_model red.smooth x.property
  unfold lieAct
  rw [m.stabilizer,m'.stabilizer,OrbitFieldStabilizer.model_kernel m,
    OrbitFieldStabilizer.model_kernel m',coneDifferential_ker,coneDifferential_ker]
  constructor
  · intro g
    rw [mem_cone_stabilizer_iff,mem_cone_stabilizer_iff]
    have he : localAd u (localAd (u⁻¹*g*u) y.val) = localAd u y.val ↔
        localAd (u⁻¹*g*u) y.val = y.val := (localAdEquiv u).injective.eq_iff
    rw [← localAd_mul,← mul_assoc u (u⁻¹*g) u,mul_inv_cancel_left,localAd_mul,hu] at he
    exact he
  intro v
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  have he := (localAdEquiv u).map_eq_zero_iff
    (x := G.model.ad y.val (localAd u⁻¹ v))
  change localAd u (G.model.ad y.val (localAd u⁻¹ v)) = 0 ↔ _ at he
  rw [← localAd_ad,← localAd_mul,mul_inv_cancel,localAd_one,hu] at he
  exact he

theorem transport (red : G.Reductive) (hc : IsConj (expPoint red y).val (expPoint red x).val) :
    ∃ e : S red y ≃ₐ[K] S red x, ∀ (c : Kˣ) b, scale red x c (e b) = e (scale red y c b) := by
  obtain ⟨u,hu⟩ := isConj_iff.mp hc
  have h : localAd u y.val = x.val := congrArg Subtype.val
    ((Function.LeftInverse.injective (psiPoint_expPoint red))
      (show expPoint red (tr y u) = expPoint red x from
        Subtype.ext ((expPoint_equivariant red u y).trans hu)))
  let e : S red y ≃ₐ[K] S red x := (motion red h).equiv
  have he (q : G.Cone) : e (regular red y q) = regular red x q := by
    apply Subtype.ext
    apply G.separating_of_smooth red.smooth
    intro g
    change g.eval (G.rightPull u (regular red y q).val) = _
    have hv : g.eval (G.rightPull u (regular red y q).val) = (g*u).eval (regular red y q).val :=
      G.regular_right _ _ _
    rw [hv,regular_eval,regular_eval]
    congr 2
    rw [localAd_mul,h]
  refine ⟨e,fun c b => ?_⟩
  let := (normal red x).target
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (S red x)) 2 (by decide)
  obtain ⟨q,hq⟩ := regular_square red y b
  apply frobenius_inj (S red x) 2
  rw [frobenius_def,frobenius_def,← map_pow,← map_pow,← map_pow,← map_pow,← hq,
    he,scale_regular,scale_regular,he]

theorem HasGenerator.move {D : ℕ} {k : ℤ} (hg : HasGenerator red y D k)
    (hc : IsConj (expPoint red y).val (expPoint red x).val) : HasGenerator red x D k := by
  obtain ⟨e,he⟩ := transport red hc
  obtain ⟨m,σ,hσ,r,hd,hs,hg⟩ := hg
  have hf := RingHom.Finite.of_surjective e.toRingEquiv.toRingHom e.surjective
  refine ⟨m,σ,hσ,e ∘ r,hd,polynomial_system e.toAlgHom e.injective hf hs ?_,hg.map e he⟩
  intro i c
  change scale red x c (e (r i)) = _ • e (r i)
  rw [he,hs.degree i c,map_smul]

end
end PhaseTwo.ManuscriptVolume
