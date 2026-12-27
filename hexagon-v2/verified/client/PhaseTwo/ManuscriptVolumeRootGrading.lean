import PhaseTwo.ManuscriptVolumeRootPolynomialAction
import PhaseTwo.ManuscriptVolumeRootBase

/-!
# The connected grading on the ordinary normalization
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

open Polynomial CharTwo.Vertex

def ordinaryProj (red : G.Reductive) (y : Null G) (j : ℤ) : S red y →+ S red y where
  toFun a := if 0 ≤ j then (polyMap red y a).coeff j.toNat else 0
  map_zero' := by simp
  map_add' a b := by simp only [map_add,coeff_add]; split <;> simp

def ordinaryGrading (red : G.Reductive) (y : Null G) :
    Regular.Grading (algebraMap K (S red y)) (ordinary red y) where
  proj := ordinaryProj red y
  homogeneous j a := by
    change ordinary red y j (if 0 ≤ j then _ else _)
    split
    · rename_i h
      exact Int.toNat_of_nonneg h ▸ ordinary_coeff a j.toNat
    intro c
    rw [map_zero,smul_zero]
  on_pure := by
    intro j a h i
    by_cases hj : 0 ≤ j
    · lift j to ℕ using hj
      change (if 0 ≤ i then (polyMap red y a).coeff i.toNat else 0) = _
      split
      · rw [polyMap_homogeneous h,coeff_C_mul_X_pow]
        split <;> split <;> first | rfl | omega
      rw [ite_eq_right (by omega : i ≠ j)]
    rw [ordinary_negative (by omega) h,map_zero,ite_self]
  decompose a := by
    let p := polyMap red y a
    refine ⟨p.support.image (fun i : ℕ => (i:ℤ)),?_⟩
    rw [Finset.sum_image (by intro i _ j _ h; exact Int.ofNat_injective h)]
    have he := polyMap_eval a 1
    rw [Units.val_one,map_one,scale_one,eval_eq_sum,Polynomial.sum_def] at he
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
    change (if 0 ≤ (i:ℤ) then (polyMap red y a).coeff (i:ℤ).toNat else 0) = _
    rw [ite_eq_left (by omega),Int.toNat_natCast,one_pow,mul_one]
  multiply := by
    intro i j x z hx hz c
    rw [map_mul,hx c,hz c,zpow_add,Units.val_mul,mul_smul,smul_mul_assoc,mul_smul_comm]
  scalar k c := by rw [AlgEquiv.commutes,zpow_zero,Units.val_one,one_smul]
  positive := fun h h' => ordinary_negative h h'

theorem ordinaryConnected (red : G.Reductive) (y : Null G) : Free.Connected K (ordinary red y) := by
  intro a h
  obtain ⟨k,hk⟩ := (ordinary_poly red y a).choose_spec.2
  change (polyMap red y a).eval 0 = _ at hk
  rw [polyMap_homogeneous (i := 0) h,pow_zero,mul_one,eval_C] at hk
  exact ⟨k,hk.symm⟩

theorem regular_homogeneous {q : ℕ} {z : G.Cone} (hz : z ∈ G.coneDegree q) :
    ordinary red y q (regular red y z) := by
  intro c
  rw [scale_regular,coneDilation_coneDegree G c hz,map_smul,zpow_natCast,
    Units.val_pow_eq_pow_val]

end
end PhaseTwo.ManuscriptVolume
