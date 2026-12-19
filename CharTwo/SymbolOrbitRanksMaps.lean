import CharTwo.CascadeRank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod

/-! # The orbit-defect rank on the actual character lattice -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
open Matrix
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} (d : F.Data)

/-- The character matrix of 1 minus the actual longest element. -/
def orbitOppZ : Matrix (Fin F.rank) (Fin F.rank) ℤ :=
  LinearMap.toMatrix' (LinearMap.id - d.w₀.toLinearMap)

/-- Evaluation against the cascade roots. -/
def orbitRootZ : Matrix (↥d.cascade) (Fin F.rank) ℤ :=
  Matrix.of fun i j => i.val j

/-- Columns are the cascade coroots. -/
def orbitCorootZ : Matrix (Fin F.rank) (↥d.cascade) ℤ :=
  Matrix.of fun i j => d.coroot j.val i

variable (L : Type) [Field L]

def orbitOpp : Module.End L (Fin F.rank → L) :=
  (d.orbitOppZ.map (Int.castRingHom L)).mulVecLin

def orbitPsi : (↥d.cascade → L) →ₗ[L] (Fin F.rank → L) :=
  (d.orbitCorootZ.map (Int.castRingHom L)).mulVecLin

def orbitAlpha : (Fin F.rank → L) →ₗ[L] (↥d.cascade → L) :=
  (d.orbitRootZ.map (Int.castRingHom L)).mulVecLin

def t₀ : ℕ := Module.finrank (ZMod 2) (LinearMap.range (d.orbitOpp (ZMod 2)))
def f : ℕ := d.r - d.t₀

theorem orbitOppZ_apply (i j : Fin F.rank) :
    d.orbitOppZ i j = (Pi.single j 1 - d.w₀ (Pi.single j 1) : F.P) i := rfl

theorem orbitOppZ_mulVec (a : F.P) : d.orbitOppZ.mulVec a = a - d.w₀ a :=
  LinearMap.toMatrix'_mulVec (LinearMap.id - d.w₀.toLinearMap) a

theorem orbitPsi_apply (x : ↥d.cascade → L) (i : Fin F.rank) :
    d.orbitPsi L x i = ∑ j : d.cascade, (d.coroot j.val i : L) * x j := rfl

theorem orbitAlpha_apply (x : Fin F.rank → L) (i : d.cascade) :
    d.orbitAlpha L x i = ∑ j, (i.val j : L) * x j := rfl

theorem orbitPsi_sum (x : ↥d.cascade → L) :
    d.orbitPsi L x = ∑ j : d.cascade, x j • fun i => (d.coroot j.val i : L) := by
  funext i
  rw [d.orbitPsi_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem orbitPsi_single (j : d.cascade) (c : L) :
    d.orbitPsi L (Pi.single j c) = c • fun i => (d.coroot j.val i : L) := by
  rw [d.orbitPsi_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),Pi.single_eq_same]
  exact fun i _ hi => by rw [Pi.single_eq_of_ne hi,zero_smul]

theorem orbitOpp_cast (a : F.P) :
    d.orbitOpp L (fun i => (a i : L)) = fun i => ((a - d.w₀ a) i : L) := by
  rw [← d.orbitOppZ_mulVec]
  funext i
  change (∑ j, (d.orbitOppZ i j : L) * (a j : L)) =
    ((∑ j, d.orbitOppZ i j * a j : ℤ) : L)
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => (Int.cast_mul _ _).symm

end CharTwo.AffineGroup.Flag.Data
