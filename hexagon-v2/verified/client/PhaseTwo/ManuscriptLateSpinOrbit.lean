import PhaseTwo.ManuscriptLateSpinDetect
import PhaseTwo.NormalFieldOrbit

/-! # Corollary 12.4, comparison with the symplectic orbit pullback -/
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
variable [CharP K 2] [IsAlgClosed K]
attribute [local instance] coord_dom coord_char
open CharTwo.AffineGroup CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Rep

def principal (K : Type) [Field K] (n : ℕ) : Polys K n →ₐ[K] MatPoly (Letter n) K :=
  evaluation K (pointP (variableMatrix (Letter n) K)) (variableMatrix (Letter n) K).diag

omit [CharP K 2] [IsAlgClosed K] in
theorem principal_eval [Algebra K R] (Z : Mat n R) :
    (evalMatrix (K := K) Z).comp (principal K n) = evaluation K (pointP Z) Z.diag := by
  rw [principal,Pf.eval_comp,Pf.point_map,variableMatrix_eval]
  exact congrArg (evaluation K _) (funext fun i => evalMatrix_X _ i i)

omit [CharP K 2] [IsAlgClosed K] in
theorem congruence [CharP R 2] (g : Sp.Mat n R) (r : ℕ) :
    let Z := g.val * pointP (Sp.origin n r R) * g.val.transpose
    pointP Z = pointP (sym g r) ∧ Z.diag = 0 := by
  intro Z
  have ha := Pf.point_alt (Z := Sp.origin n r R) (gram_transpose _ _)
  have hd : Z.diag = 0 := by
    rw [show Z = _ from rfl,Pf.diag_product ha.transpose,
      show (pointP (Sp.origin n r R)).diag = 0 from funext ha.diag,Matrix.mulVec_zero]
  refine ⟨?_,hd⟩
  rw [Pf.point_decompose,hd]
  have he : Matrix.vecMulVec (0 : Vec n R) (0 : Vec n R) = 0 := by ext; simp [Matrix.vecMulVec_apply]
  rw [he,add_zero,sym,Sp.point_congruence _ (Sp.origin n r R) (gram_transpose _ _)]
  exact (show (frobenius R 2).mapMatrix Z = _ by
    rw [show Z = _ from rfl,map_mul,map_mul,Sp.trans_map,Sp.altOrigin_map]
    rfl)

theorem orbit_choice (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n r : ℕ) (alt : Bool) :
    ∃ x : Null (Sp.group K n),
      test (generic K n) r alt (K := K) = (Sp.orbitPull x).comp (principal K n) ∧
        ∃ Z : Mat n (Sp.Coord K n), Sp.orbitPull x = evalMatrix Z ∧ Z.transpose = Z := by
  let G := Sp.group K n
  let g := generic K n
  have h (Z : Mat n K) (ht : Z.transpose = Z) (hz : Z * sympJ K n * Z = 0) :
      ∃ x : Null G, Sp.orbitPull x = evalMatrix
        (g.val * (algebraMap K (Sp.Coord K n)).mapMatrix Z * g.val.transpose) := by
    obtain ⟨x,hx⟩ := Sp.realizes_matrix ht hz
    exact ⟨x,Sp.orbitPull_test hx G.generic⟩
  cases alt
  · obtain ⟨x,hx⟩ := h (Sp.origin n r K) (gram_transpose _ _) (Sp.origin_square _ _ _)
    rw [Sp.origin_map] at hx
    refine ⟨x,by rw [hx,principal_eval];rfl,_,hx,?_⟩
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      show (Sp.origin n r (Sp.Coord K n)).transpose = Sp.origin n r _ from gram_transpose _ _,
      ← Matrix.mul_assoc]
  obtain ⟨ha,hz,_⟩ := Sp.altOrigin_facts K n r
  obtain ⟨x,hx⟩ := h (pointP (Sp.origin n r K)) ha.transpose hz
  rw [Sp.altOrigin_map] at hx
  obtain ⟨hp,hv⟩ := congruence g r
  refine ⟨x,by rw [hx,principal_eval,hp,hv];rfl,_,hx,?_⟩
  have ht := Pf.point_alt (Z := Sp.origin n r (Sp.Coord K n)) (gram_transpose _ _)
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,ht.transpose,
    ← Matrix.mul_assoc]

theorem orbit_val (x : Null (Sp.group K n)) (z : MatPoly (Letter n) K) :
    (group_inclusion (Sp.reductive K n) x (Sp.orbitMap x z)).val = Sp.orbitPull x z := by
  let red := Sp.reductive K n
  have m := group_model red x
  exact compare_pull ((Sp.group K n).separating_of_smooth red.smooth) m.equiv m.base _

end
end PhaseTwo.ManuscriptLate.Spin
