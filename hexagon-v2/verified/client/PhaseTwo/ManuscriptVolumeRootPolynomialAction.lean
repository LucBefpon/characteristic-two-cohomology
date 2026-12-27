import PhaseTwo.ManuscriptVolumeRootEven
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Recovering all ordinary degree projections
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

/-- Weight spaces for ordinary scalar multiplication on Lie vectors. -/
def ordinary (red : G.Reductive) (y : Null G) (i : ℤ) (x : S red y) : Prop :=
  ∀ c : Kˣ, scale red y c x = (↑(c^i) : K) • x

def polyMap (red : G.Reductive) (y : Null G) : S red y →+ Polynomial (S red y) where
  toFun a := (ordinary_poly red y a).choose
  map_zero' := by
    let := (normal red y).target
    apply poly_ext (K := K)
    intro c
    rw [(ordinary_poly red y 0).choose_spec.1,map_zero,eval_zero]
  map_add' a b := by
    let := (normal red y).target
    apply poly_ext (K := K)
    intro c
    rw [(ordinary_poly red y (a+b)).choose_spec.1,map_add,eval_add,
      (ordinary_poly red y a).choose_spec.1,(ordinary_poly red y b).choose_spec.1]

theorem polyMap_eval (a : S red y) (c : Kˣ) :
    (polyMap red y a).eval (algebraMap K (S red y) c.val) = scale red y c a :=
  (ordinary_poly red y a).choose_spec.1 c

theorem ordinary_coeff (a : S red y) (i : ℕ) :
    ordinary red y i ((polyMap red y a).coeff i) := by
  let := (normal red y).target
  intro c
  let p := polyMap red y a
  let g := (scale red y c).toAlgHom.toRingHom
  have he : p.map g = p.comp (C (algebraMap K (S red y) c.val) * X) := by
    apply poly_ext (K := K)
    intro j
    have hg : g (algebraMap K (S red y) j.val) = algebraMap K (S red y) j.val :=
      AlgEquiv.commutes (scale red y c) _
    rw [← hg,eval_map_apply,hg,eval_comp,eval_mul,eval_C,eval_X,← map_mul,
      ← Units.val_mul]
    change scale red y c ((polyMap red y a).eval _) = (polyMap red y a).eval _
    rw [polyMap_eval,polyMap_eval,scale_mul]
  have hh := congrArg (fun q : Polynomial (S red y) => q.coeff i) he
  rw [coeff_map,comp_C_mul_X_coeff] at hh
  change g (p.coeff i) = _ • p.coeff i
  rw [hh,zpow_natCast,Units.val_pow_eq_pow_val,Algebra.smul_def,map_pow,mul_comm]

theorem polyMap_homogeneous {i : ℕ} {a : S red y} (h : ordinary red y i a) :
    polyMap red y a = C a * X ^ i := by
  let := (normal red y).target
  apply poly_ext (K := K)
  intro c
  rw [polyMap_eval,h c,eval_mul,eval_C,eval_pow,eval_X,zpow_natCast,Units.val_pow_eq_pow_val,
    Algebra.smul_def,map_pow,mul_comm]

theorem ordinary_negative {i : ℤ} {a : S red y} (hi : i < 0) (h : ordinary red y i a) : a = 0 := by
  let := (normal red y).target
  have he : X ^ (-i).toNat * polyMap red y a = C a := by
    apply poly_ext (K := K)
    intro c
    rw [eval_mul,eval_pow,eval_X,polyMap_eval,h c,eval_C,Algebra.smul_def,← mul_assoc,
      ← map_pow,← map_mul,← Units.val_pow_eq_pow_val,← Units.val_mul,← zpow_natCast,
      Int.toNat_of_nonneg (by omega),← zpow_add,neg_add_cancel,zpow_zero,
      Units.val_one,map_one,one_mul]
  have hz := congrArg (eval 0) he
  rw [eval_mul,eval_pow,eval_X,zero_pow (by omega : (-i).toNat ≠ 0),zero_mul,eval_C] at hz
  exact hz.symm

end
end PhaseTwo.ManuscriptVolume
