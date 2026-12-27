import PhaseTwo.ManuscriptLateSODetect

/-! # Corollary 12.4, a nonempty open set of the parameter space -/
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
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite
variable [CharP K 2]

def body [CharP R 2] (g : Sp.Mat n R) := (g.val * E n R).map (frobenius R 2)

def openTest [CharP R 2] [Algebra K R] (g : Sp.Mat n R) (z : Fin n → K) : R :=
  ((E n R).transpose * body g).det *
    quad ((body g).mulVec (fun i => algebraMap K R (z i)))

theorem body_iso (g : Sp.Mat n K) : (body g).transpose * sympJ K n * body g = 0 := by
  have h : (g.val * E n K).transpose * sympJ K n * (g.val * E n K) = 0 := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mul_assoc g.val.transpose,← Matrix.mul_assoc (g.val.transpose * _),g.property,
      ← Matrix.mul_assoc,E,Matrix.transpose_transpose,Pf.select_iso]
  have he := congrArg (fun M : Small n K => M.map (frobenius K 2)) h
  simp only [Matrix.map_mul,Matrix.transpose_map,Pf.map_symp,Matrix.map_zero _ (map_zero _)] at he
  simpa only [body,Matrix.map_mul] using he

omit [CharP K 2] in
theorem body_map [CharP R 2] [CharP S 2] (φ : R →+* S) (g : Sp.Mat n R) :
    (body g).map φ = body (Sp.Mat.map n φ g) := by
  have he : ((g.val * E n R).map (frobenius R 2)).map φ =
      ((g.val * E n R).map φ).map (frobenius S 2) := by
    ext i j
    simp only [Matrix.map_apply,frobenius_def,map_pow]
  rw [body,he,Matrix.map_mul,E_map]
  rfl

omit [CharP K 2] in
theorem open_map [CharP R 2] [CharP S 2] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (g : Sp.Mat n R) (z : Fin n → K) :
    φ (openTest g z) = openTest (Sp.Mat.map n φ.toRingHom g) z := by
  have hd : φ (((E n R).transpose * body g).det) =
      ((E n S).transpose * body (Sp.Mat.map n φ.toRingHom g)).det := by
    rw [show φ (((E n R).transpose * body g).det) =
      (((E n R).transpose * body g).map φ.toRingHom).det from RingHom.map_det φ.toRingHom _,
      Matrix.map_mul,Matrix.transpose_map,E_map,body_map]
  rw [openTest,map_mul,hd,openTest,← body_map]
  congr 1
  simp [quad,Matrix.mulVec,dotProduct,map_sum]

theorem open_nonzero (z : Fin n → K) (hz : ∃ j, z j = 1) :
    ∃ g : Sp.Mat n K, openTest g z ≠ 0 := by
  obtain ⟨j,hj⟩ := hz
  let d : Fin n → K := Pi.single j 1
  let Y := baseFrame d
  have hy : IsUnit (select n K * Y).det := by
    have he := base_top d
    rw [E,Matrix.transpose_transpose] at he
    rw [show Y = baseFrame d from rfl,he,Matrix.det_one]
    exact isUnit_one
  obtain ⟨g,hg⟩ := Pf.complete (base_iso d) hy
  have hb : body g = Y := by
    have hd : (Matrix.diagonal (fun i => d i ^ 2)).map (frobenius K 2) =
        Matrix.diagonal (fun i => d i ^ 2) := by
      ext i l
      simp [d,Pi.single_apply,Matrix.diagonal_apply,apply_ite (frobenius K 2)]
    rw [body,show g.val * E n K = Y from Pf.agree_col _ _ hg]
    unfold Y
    rw [baseFrame,Matrix.map_add _ (map_add _),Matrix.map_mul,E_map,F_map,hd]
  refine ⟨g,?_⟩
  rw [openTest,hb,show Y = baseFrame d from rfl,base_top,Matrix.det_one,one_mul,
    q_combination (base_iso d) (base_quad d)]
  simp [d,single_dotProduct,hj]

end
end PhaseTwo.ManuscriptLate.SO
