import PhaseTwo.CReviewInterval
import PhaseTwo.ResidualRootSimple

/-!
# Identification of the face indices on the two residual groups
-/

noncomputable section
namespace PhaseTwo.CReview

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
open _root_.PhaseTwo.Chart
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

universe u
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {I J : Finset F.P} {w v : F.P ≃ₗ[ℤ] F.P} {n y : G.Point K} {x x₀ : Null G}
    {red : G.Reductive}


variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  {M : AffineGroup K B} {D : M.Flag} {dM : D.Data} {e : M.Hom G}
  {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ} {m : M.Point K}
  {uM : D.P ≃ₗ[ℤ] D.P} {Q : AffineGroup K C} {V : Q.Flag} {dQ : V.Data}
  {α : M.Hom Q} {j : V.P →ₗ[ℤ] F.P} {uQ : V.P ≃ₗ[ℤ] V.P}
  {IM : Finset D.P} {IQ : Finset V.P}

theorem simple_images (hj : OppositionStable d J)
    (hx : FaceConclusion.{u} red d J (lieAct red x₀) (lieU red x₀))
    (hn : IsConj (expPoint red x₀).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap) (b : FixedBase d w e dM ρ)
    (p : Plus F w n hρ) (pr : Projected d w dQ j) :
    (simpleRoots dQ.roots).image j = J ∧ J.image ρ = simpleRoots dM.roots := by
  have hn' : n^2 = 1 := (invol_iff _).mpr
    (conjugate_inv ((invol_iff _).mp (expPoint red x₀).property) hn)
  refine ⟨(pr.open_simple red hw hn' ho).trans (fixed_indices hj hx hn ho hw),?_⟩
  obtain ⟨h,_,_,_⟩ := reductive_root_hypotheses d red
  have hs := (open_label red d hn' hw (open_cell_self ho)).2.2
  ext a
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have hf := (fixed_iff_index hj hx hn ho hw (hj.1 ha)).mpr ha
    exact (b.simple p h.positive hs hf).mpr (hj.1 ha)
  intro ha
  obtain ⟨a,_,hf,rfl⟩ := (b.positive a).mp (mem_simpleRoots.mp ha).1
  exact ⟨a,(fixed_iff_index hj hx hn ho hw ((b.simple p h.positive hs hf).mp ha)).mp hf,rfl⟩

variable [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redM : M.Reductive} {redQ : Q.Reductive} {zM : Null M} {z : Null Q}

/-- Under the quotient map and the fixed-group embedding, the two residual
face indices are exactly the original index of the containing closure. -/
theorem residual_indices (hi : OppositionStable d I) (hj : OppositionStable d J)
    (hx : FaceConclusion.{u} red d I (lieAct red x) (lieU red x))
    (hx₀ : FaceConclusion.{u} red d J (lieAct red x₀) (lieU red x₀))
    (hn : IsConj (expPoint red x₀).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap)
    (hy : IsConj (expPoint red x).val y) (ho' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap)
    (b : FixedBase d w e dM ρ) (p : Plus F w n hρ) (pr : Projected d w dQ j)
    (lab : Matched d w v n y e α dM dQ ρ j m uM uQ)
    (hm : (expPoint redM zM).val = m) (hz : (expPoint redQ z).val = α.point m)
    (hiM : OppositionStable dM IM) (hiQ : OppositionStable dQ IQ)
    (hxM : FaceConclusion.{u} redM dM IM (lieAct redM zM) (lieU redM zM))
    (hxQ : FaceConclusion.{u} redQ dQ IQ (lieAct redQ z) (lieU redQ z)) :
    IQ.image j = I ∧ I.image ρ = IM := by
  obtain ⟨h,_,_,_⟩ := reductive_root_hypotheses d red
  have hsub := (interval_actions h hi hj hx hx₀ hn ho hw hy ho' hv p pr lab).1
  obtain ⟨hq,hm'⟩ := simple_images hj hx₀ hn ho hw b p pr
  have hconj : IsConj (expPoint redQ z).val (α.point m) := by rw [hz]
  have hconjm : IsConj (expPoint redM zM).val m := by rw [hm]
  have hqeq : IQ.image j = I := by
    ext a
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      have hf := (fixed_iff_index hiQ hxQ hconj lab.dense lab.quotient (hiQ.1 ha)).mpr ha
      have hja : j a ∈ J := hq ▸ Finset.mem_image_of_mem j (hiQ.1 ha)
      exact (fixed_iff_index hi hx hy ho' hv (hj.1 hja)).mp (by rw [← lab.projection,hf])
    intro ha
    have hj' := hsub ha
    rw [← hq] at hj'
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hj'
    have hf := (fixed_iff_index hi hx hy ho' hv (hi.1 ha)).mpr ha
    exact ⟨a,(fixed_iff_index hiQ hxQ hconj lab.dense lab.quotient ha').mp
      (pr.injective ((lab.projection a).trans hf)),rfl⟩
  refine ⟨hqeq,?_⟩
  ext a
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have hf := (fixed_iff_index hi hx hy ho' hv (hi.1 ha)).mpr ha
    have hma : ρ a ∈ simpleRoots dM.roots := hm' ▸ Finset.mem_image_of_mem ρ (hsub ha)
    exact (fixed_iff_index hiM hxM hconjm lab.label.dense lab.label.imp hma).mp
      (by rw [← lab.restriction,hf])
  intro ha
  have hf := (fixed_iff_index hiM hxM hconjm lab.label.dense lab.label.imp (hiM.1 ha)).mpr ha
  have hs := hiM.1 ha
  rw [← hm',← hq] at hs
  obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨a,ha'',rfl⟩ := Finset.mem_image.mp ha'
  have hv' : j (uQ a) = j a := p.inj_fixed (pr.fixed _) (pr.fixed _)
    (by rw [lab.projection,lab.restriction,hf])
  have hj' : j a ∈ J := hq ▸ Finset.mem_image_of_mem j ha''
  exact ⟨j a,(fixed_iff_index hi hx hy ho' hv (hj.1 hj')).mp
    ((lab.projection a).symm.trans hv'),rfl⟩

end PhaseTwo.CReview
end
