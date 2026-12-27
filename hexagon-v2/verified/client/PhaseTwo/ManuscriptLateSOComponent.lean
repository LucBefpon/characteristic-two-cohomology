import PhaseTwo.ManuscriptLateSOLift

/-! # Corollary 12.4, the special component

Use the affine identity component test by idempotents. An idempotent
function is detected on all domain-valued points. A family over a domain
therefore takes values in just one component.
-/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select)
variable {A B C : Small n R} {s : Fin n → R}
open CharTwo.AffineGroup.Representation

def Special (g : End n alt K) : Prop :=
  Orthogonal g ∧ ∀ p : MatPoly (Index n alt) K,
    (∀ (T : Type) [CommRing T] [Algebra K T] [IsDomain T] (h : End n alt T),
      Orthogonal h → (evalMatrix h p)^2 = evalMatrix h p) →
    evalMatrix g p = evalMatrix (1 : End n alt K) p

theorem connected [Algebra K R] [IsDomain R] {g : End n alt K} (hg : Orthogonal g)
    (u : End n alt R) (hu : Orthogonal u)
    (x y : R →ₐ[K] K) (hx : u.map x = g) (hy : u.map y = 1) : Special g := by
  refine ⟨hg,fun p hp => ?_⟩
  have h := hp R u hu
  have hd : evalMatrix u p * (evalMatrix u p - 1) = 0 := by
    rw [mul_sub,← pow_two,h,mul_one,sub_self]
  have he : x (evalMatrix u p) = y (evalMatrix u p) := by
    rcases mul_eq_zero.mp hd with h0|h1
    · rw [h0,map_zero,map_zero]
    rw [sub_eq_zero.mp h1,map_one,map_one]
  rwa [← AlgHom.comp_apply,← AlgHom.comp_apply,evalMatrix_comp,evalMatrix_comp,hx,hy] at he

theorem E_map (φ : R →+* S) (n : ℕ) : (E n R).map φ = E n S := by
  ext i j
  simp [E_entry,apply_ite φ]

theorem F_map (φ : R →+* S) (n : ℕ) : (F n R).map φ = F n S := by
  ext i j
  simp [F_entry,apply_ite φ]

theorem parabolic_map (φ : R →+* S) (A B C : Small n R) :
    (parabolic A B C).map φ = parabolic (A.map φ) (B.map φ) (C.map φ) := by
  simp only [parabolic,Matrix.map_mul,Matrix.map_add _ (map_add φ),Matrix.transpose_map,E_map,F_map]

theorem lift_map (φ : R →+* S) (g : Mat n R) (v : Vec n R) :
    (lift alt g v).map φ = lift alt (g.map φ) (fun i => φ (v i)) := by
  ext i j
  cases i <;> cases j <;> simp [lift,Matrix.one_apply,apply_ite φ]

theorem orth_map (φ : R →+* S) (A B C : Small n R) (s : Fin n → R) :
    (orth alt A B C s).map φ =
      orth alt (A.map φ) (B.map φ) (C.map φ) (fun i => φ (s i)) := by
  rw [orth,lift_map,parabolic_map,orth]
  have h : (fun i => φ ((E n R).mulVec s i)) =
      (E n S).mulVec (fun i => φ (s i)) := by
    rw [← E_map φ n]
    ext i
    simp [Matrix.mulVec,dotProduct]
  rw [h]

end
end PhaseTwo.ManuscriptLate.SO
