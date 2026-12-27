import PhaseTwo.ManuscriptIdealSquare

/-!
# Detection of ordinary highest vectors by the surviving face

Choose a representative on the open Borel orbit. The anti-invariant
weights are precisely those in the face. Apply this to the untwisted
square of the proposed highest vector.
-/
namespace PhaseTwo.ManuscriptIdeal
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}
open CharTwo.Extension.TangentAndRees CharTwo.Extension.FaceData
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem realized (red : G.Reductive) (d : F.Data) (x : Null G)
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n) :
    w.symm = w ∧ ∃ m : G.Point K, IsConj (expPoint red x).val m ∧ OpenAt F m ∧
      F.Implements m w.toLinearMap := by
  obtain ⟨m,hc,_,hm,v,hv,hi,_⟩ := exists_open_normalizer red d _ (expPoint red x).property
  have h : OpenCell F (expPoint red x).val m := by
    refine ⟨1,F.plus.one_mem,1,F.plus.one_mem,?_⟩
    rw [one_mul,mul_one]
    exact ⟨hc,hm⟩
  rw [open_cell_unique red d hn hv ho h]
  exact ⟨hi,m,hc,hm,hv⟩

theorem survives (red : G.Reductive) (x : Null G)
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n)
    {v : G.Involutions} (hv : d.weights.Highest (G.involutionAction red.smooth).rep.onPoints a v)
    (hne : v ≠ 0) (hd : d.Dominant a) (hw : w a = -a) : groupRes red x v ≠ 0 := by
  obtain ⟨_,m,hc,hm,hn'⟩ := realized red d x hn ho
  obtain ⟨J,⟨_,hL,hG⟩,_⟩ := paired_face.{0} red d x
  have hf := (CReview.face_iff hL hc hm hn' a).mpr ⟨hd,hw⟩
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  let j : d.Λ := ⟨a,hf.1⟩
  have hs : groupU red x (highestVec u j).val ≠ 0 := (hG.survives u j).mpr hf
  have e := PointEquivariant.of_equivariant (equiv_into red)
  let y : (G.cupUntwist red.smooth).upperFixed F := ⟨into red v,
    e.map_upperFixed (fun g hg => ((G.involutionAction red.smooth).act_rep g v).symm.trans
      (hv.2 g hg))⟩
  have hw' : y.val ∈ d.weight (G.cupUntwist red.smooth).rep j.val := e.map_weight hv.1
  have hy : y.val ≠ 0 := into_nonzero red hne
  apply restrict_nonzero red x
  change groupU red x y.val ≠ 0
  have he := upperFixed_eq_smul_highestVec u (lam := j) hw'
  have h : (u.equiv y).coeff j ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    exact hy (congrArg Subtype.val he)
  exact (congrArg (fun b : (G.cupUntwist red.smooth).upperFixed F =>
    groupU red x b.val) he).trans_ne (by rw [Subalgebra.coe_smul,map_smul];exact smul_ne_zero h hs)

end
end PhaseTwo.ManuscriptIdeal
