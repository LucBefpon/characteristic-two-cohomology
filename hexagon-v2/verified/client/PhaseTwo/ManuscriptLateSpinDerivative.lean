import PhaseTwo.ManuscriptLateSpinVary

/-! # Corollary 12.4, differentiating the scalar equation along a symplectic shear -/
namespace PhaseTwo.ManuscriptLate.Spin
open SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite

def value (g : Sp.Mat n R) (r : ℕ) (alt : Bool) :=
  quadratic (part r (frames g)) (vector r alt (frames g))

def slope (g : Sp.Mat n R) (r : ℕ) (alt : Bool) (i : Fin n) :=
  quad (along r (frames g) i) + mark n r alt R i ^ 2

theorem value_map (φ : R →+* S) (g : Sp.Mat n R) (r : ℕ) (alt : Bool) :
    φ (value g r alt) = value (Sp.Mat.map n φ g) r alt := by
  rw [value,quadratic_map,part_map,vector_map,frames_map]; rfl

theorem along_map (φ : R →+* S) (Y : Rect n R) (r : ℕ) (i : Fin n) :
    (fun a => φ (along r Y i a)) = along r (Y.map φ) i := by
  rw [along,along,← edge_map φ n r]
  ext a
  simp [Matrix.mulVec,dotProduct]

theorem slope_map (φ : R →+* S) (g : Sp.Mat n R) (r : ℕ) (alt : Bool) (i : Fin n) :
    φ (slope g r alt i) = slope (Sp.Mat.map n φ g) r alt i := by
  rw [slope,map_add,map_pow,quad_map,along_map,frames_map,congrFun (mark_map φ n r alt) i]
  rfl

variable [CharP R 2]

theorem variation (g : Sp.Mat n R) (r : ℕ) (alt : Bool) (i : Fin n) (c : R) :
    ∃ a : R, value (g * shear (Pi.single i c)) r alt =
      value g r alt + c * slope g r alt i + c^2 * a := by
  let z := (mates g).col i
  let w := along r (frames g) i
  refine ⟨scalar (wedge z w) + (mark n r alt R i)^2 * quad z,?_⟩
  rw [value,shear_single,part_change,vector_change,quadratic,expand,
    wedge_pair (part_alt _ _) (part_mate _ _ _) (part_along _ _ _),
    quad_add,quad_smul,polar_symm,polar_smul,polar_symm,vector_mate,value,quadratic,slope]
  unfold z w
  ring

theorem variation_slope (g : Sp.Mat n R) (r : ℕ) (alt : Bool) (i j : Fin n) (c : R) :
    slope (g * shear (Pi.single i c)) r alt j = slope g r alt j +
      (c^2 * quad ((mates g).col i) + c) * (edge n r R i j)^2 := by
  rw [slope,slope,along,along,quad_form,quad_form]
  have ht (k : Fin n) :
      quad ((frames (g * shear (Pi.single i c))).col k) * ((edge n r R).col j k)^2 =
        quad ((frames g).col k) * ((edge n r R).col j k)^2 +
        if k = i then (c^2 * quad ((mates g).col i) + c) * (edge n r R i j)^2 else 0 := by
    rw [shear_quad,Pi.single_apply,Matrix.col_apply]
    split
    · subst k;ring
    simp
  simp_rw [ht]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),add_right_comm]

open Polynomial

def deform (g : Sp.Mat n R) (i : Fin n) : Sp.Mat n R[X] :=
  Sp.Mat.map n C g * shear (Pi.single i X)

theorem specialize (g : Sp.Mat n R) (i : Fin n) :
    Sp.Mat.map n (evalRingHom 0) (deform g i) = g := by
  have he : (fun j => evalRingHom (0:R) ((Pi.single i X : Fin n → R[X]) j)) = 0 := by
    ext j
    simp [Pi.single_apply,apply_ite (evalRingHom _)]
  rw [deform,map_mul,shear_map,he,shear_zero,mul_one]
  exact Subtype.ext (Matrix.ext fun a b => eval_C)

theorem slope_same (g : Sp.Mat n R) (r : ℕ) (alt : Bool) (i : Fin n) :
    slope (deform g i) r alt i = C (slope g r alt i) := by
  rw [deform,variation_slope,edge_diag,slope_map]
  simp

theorem slope_other (g : Sp.Mat n R) (alt : Bool) {i j : Fin n}
    (hi : i.val < r) (hj : j.val < r) (hne : i ≠ j) :
    (slope (deform g i) r alt j).coeff 1 = 1 := by
  rw [deform,variation_slope,← slope_map]
  simp [edge,hi,hj,hne,coeff_X_pow_mul']

theorem value_coeff (g : Sp.Mat n R) (r : ℕ) (alt : Bool) (i : Fin n) :
    (value (deform g i) r alt).coeff 1 = slope g r alt i := by
  obtain ⟨a,h⟩ := variation (Sp.Mat.map n C g) r alt i X
  rw [deform,h,← slope_map,← value_map]
  simp [coeff_X_pow_mul']

end
end PhaseTwo.ManuscriptLate.Spin
