import PhaseTwo.ManuscriptVolumeRootCoordinate
import PhaseTwo.COrderDegree

/-!
# Dilation on the subring fixed by the infinitesimal group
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

open CharTwo.Vertex CharTwo.Extension2C.PoincareOrbits

abbrev incl (red : G.Reductive) (y : Null G) : lieRing red y →ₐ[K] S red y :=
  middle (lieAct red y) (atRep y.property) red.smooth

abbrev part (red : G.Reductive) (y : Null G) :=
  firstPart (lieAct red y) (quotient y.property)

def grading (red : G.Reductive) (y : Null G) :
    Regular.Grading (algebraMap K (lieRing red y)) (part red y) :=
  firstGrading red (cone_model red.smooth y.property).equiv (quotient_surjective y.property)
    (closure_homogeneous y.property (scalable red y.property)) (lieU_surj red y)

theorem incl_inj (red : G.Reductive) (y : Null G) : Function.Injective (incl red y) :=
  fun _ _ h => Subtype.ext ((normal red y).injective h)

theorem scale_part {m : ℤ} {z : lieRing red y} (hz : part red y m z) (c : Kˣ) :
    scale red y c (incl red y z) = ((c ^ m : Kˣ) : K) • incl red y z := by
  by_cases hm : 0 ≤ m
  · obtain ⟨a,ha,he⟩ := hz
    have he' : incl red y z = regular red y a :=
      congrArg (inj red y) he.symm
    rw [conePart,ite_eq_left hm] at ha
    rw [he',scale_regular,coneDilation_coneDegree G c ha,map_smul,
      ← Units.val_pow_eq_pow_val,← zpow_natCast,Int.toNat_of_nonneg hm]
  rw [(grading red y).positive (by omega) hz,map_zero,map_zero,smul_zero]

theorem stable (red : G.Reductive) (y : Null G) (c : Kˣ) (x : lieRing red y) :
    ∃ z, incl red y z = scale red y c (incl red y x) := by
  let L := grading red y
  obtain ⟨T,hT⟩ := L.decompose x
  refine ⟨∑ m ∈ T, ((c ^ m : Kˣ) : K) • L.proj m x,?_⟩
  conv_rhs => rw [← hT,map_sum,map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,scale_part (L.homogeneous i x)]

theorem base_equiv (red : G.Reductive) (y : Null G) (c : Kˣ) :
    ∃ β : lieRing red y ≃ₐ[K] lieRing red y,
      ∀ b, scale red y c (incl red y b) = incl red y (β b) := by
  let f := incl red y
  let g := scale red y c
  have hf := incl_inj red y
  choose b hb using stable red y c
  let u : lieRing red y →ₐ[K] lieRing red y :=
    { toFun := b
      map_zero' := hf (by rw [hb,map_zero,map_zero])
      map_one' := hf (by rw [hb,map_one,map_one])
      map_add' := fun x z => hf (by rw [hb,map_add,map_add,map_add,hb,hb])
      map_mul' := fun x z => hf (by rw [hb,map_mul,map_mul,map_mul,hb,hb])
      commutes' := fun k => hf (by rw [hb,AlgHom.commutes,AlgEquiv.commutes]) }
  have hi : Function.Injective u := fun x z he => hf (g.injective
    ((hb x).symm.trans ((congrArg f he).trans (hb z))))
  have hs : Function.Surjective u := by
    intro x
    obtain ⟨z,hz⟩ := stable red y c⁻¹ x
    refine ⟨z,hf ((hb z).trans ?_)⟩
    rw [hz,scale_mul,mul_inv_cancel,scale_one]
  exact ⟨AlgEquiv.ofBijective u ⟨hi,hs⟩,fun x => (hb x).symm⟩

end
end PhaseTwo.ManuscriptVolume
