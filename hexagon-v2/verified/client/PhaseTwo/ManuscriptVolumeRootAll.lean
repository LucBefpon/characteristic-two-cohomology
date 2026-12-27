import PhaseTwo.ManuscriptVolumeRootAt

/-!
# Proposition 10.1, with ordinary canonical grading for every Lie orbit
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

open CharTwo.Vertex CharTwo.Vertex.Free CharTwo.Extension
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

open _root_.PhaseTwo.ManuscriptOrdinary _root_.PhaseTwo.Criteria
open CharTwo.Extension.Rigidity
universe u

/-- The two ordinary rings and the obstruction at this orbit. The group
case has zero additive defect. The ordinary Lie grading below is on the
full normalization, irrespective of the good-filtration criterion. -/
def OrdinaryStatements (red : G.Reductive) (d : F.Data) (x : Null G) (n : G.Point K)
    (w : F.P ≃ₗ[ℤ] F.P) : Prop :=
  let H := moving_group F n
  Ordinary.{u} red.smooth d w (groupAction red x) (orbit_normal_action red x)
    (group_inclusion red x) ∧
  Normalizes (lieAct red x) (modelAction (lieAct red x) (atRep x.property) red.smooth) (inj red x) ∧
  ∃ (redL : (Hull.scheme H).Reductive) (FL : (Hull.scheme H).Flag)
    (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P) (J : Finset F.P),
    IsLevi (Hull.incl H) ∧ RootPosition d (Hull.incl H) dL e w ∧
    OppositionStable d J ∧ FaceConclusion.{0} red d J (lieAct red x) (lieU red x) ∧
    (∀ hs : d.RootSupport, ∀ hj : OppositionStable d J, ∀ a, w a = d.w₀ (w_J hs hj.1 a)) ∧
    (additive dL = 0 ↔ CascadeCorootsMod2Indep redL) ∧
    (GoodNormalization d (lieAct red x) ↔ additive dL = 0) ∧
    (GoodIntermediate d (lieAct red x) ↔ additive dL = 0) ∧
    (additive dL = 0 → ∃ i : Coord x.property →ₐ[K] orbit_normal red x,
      Ordinary.{u} red.smooth d w (lieAct red x) (orbit_normal_action red x) i) ∧
    d.degree (deltaFace d J) = 2 * (d.degree (deltaFace d J) / 2) ∧
    CanonicalForm (scale red x) (ordinary red x) (D_J d J)
      (d.degree (deltaFace d J) / 2 + additive dL)

theorem proposition10_1_at (red : G.Reductive) (d : F.Data) (x : Null G)
    (hn : F.Implements n w.toLinearMap) (ho : OpenAt F n) (hc : IsConj (expPoint red x).val n) :
    OrdinaryStatements.{u} red d x n w := by
  let H := moving_group F n
  have hm : OpenCell F (expPoint red x).val n := by
    refine ⟨1,F.plus.one_mem,1,F.plus.one_mem,?_⟩
    rw [one_mul,mul_one]
    exact ⟨hc,ho⟩
  obtain ⟨redL,hι,⟨FL,dL,e,h⟩,hN,hI,hg⟩ := lie_ordinary.{u} red d x hn hm
  have ht : ((Hull.incl H).point (R := K)).range ≤ H :=
    (Hull.rational H (neutral_closed (Hull.centralizer_closed _))).le
  have hz := additive_zero redL dL
  obtain ⟨J,⟨hj,hl,_⟩,_⟩ := paired_face.{0} red d x
  exact ⟨group_ordinary red d x hn hm,normal red x,redL,FL,dL,e,J,hι,h,hj,hl,
    fun hs hj' => CReview.open_action hs hj' hl hc ho hn,hz,hN.trans hz.symm,
    hI.trans hz.symm,fun ha => hg (hz.mp ha),canonical_at red redL hι ht hn ho h x hc hj hl⟩

theorem proposition10_1 (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ (n : G.Point K) (w : F.P ≃ₗ[ℤ] F.P), F.Implements n w.toLinearMap ∧ OpenAt F n ∧
      IsConj (expPoint red x).val n ∧ OrdinaryStatements.{u} red d x n w := by
  obtain ⟨g,ho,w,hn,_⟩ := orbit_kernel_test red d x
  have hc : IsConj (expPoint red x).val (expPoint red (tr x g)).val :=
    isConj_iff.mpr ⟨g,(expPoint_equivariant red g x).symm⟩
  exact ⟨_,w,hn,ho,hc,proposition10_1_at red d x hn ho hc⟩

end
end PhaseTwo.ManuscriptVolume
