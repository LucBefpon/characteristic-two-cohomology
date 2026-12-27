import PhaseTwo.ManuscriptLateSpinCentral
import PhaseTwo.ManuscriptLateSmallKernel

/-! # Corollaries 12.4 and 12.5, the matrix differential on the universal cone -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}

open CharTwo.AffineGroup.Representation CharTwo.AffineGroup.DualTest CharTwo.Symbol.Jets
open Minors (Letter)
open SO (Index)
open CharTwo.AstraSprint.Lines
variable {r : ℕ}

def family : Small.Family G n alt where
  ρ := fun _ _ _ _ => M.vectorHom
  natural := fun g φ => (M.natural g φ).symm
  domain := fun g => (M.orthogonal g).1

def differential := M.coeff.map (G.vector G.polyD.restrict)

theorem differentiates : Small.Differential M.red M.family M.differential := by
  let := Small.infinitesimal_char M.red
  change M.coeff.map (Small.generic G).eval = identityPlus M.differential
  ext i j
  rw [Matrix.map_apply,identityPlus_apply (K := K)]
  have he : G.ε (M.coeff i j) = (1 : SO.End n alt K) i j :=
    congrArg (fun m : SO.End n alt K => m i j) (M.at_one (R := K))
  change cut K 2 (Polynomial.C (algebraMap K G.Cone (G.ε (M.coeff i j))) +
    Polynomial.X * Polynomial.C (G.vector G.polyD.restrict (M.coeff i j))) = _
  rw [he,Matrix.one_apply,Matrix.one_apply]
  simp only [apply_ite (algebraMap K G.Cone),map_zero,map_one]
  rfl

omit [IsAlgClosed K] in
theorem differential_at (hx : G.rsq x = 0) :
    M.differential.map (coneEval x hx) = M.op x := by
  ext i j
  rw [differential,Matrix.map_apply,Matrix.map_apply,G.vector_apply,coneEval_poly,G.linearJet_apply,
    Restricted.atVector_linear,M.tangent]
  rfl

def restore (K : Type) [Field K] (n : ℕ) (alt : Bool) :=
  let T := variableMatrix (Index n alt) K
  Pf.evaluation K (SO.matrix T) (SO.vector T)

omit [CharP K 2] [IsAlgClosed K] in
theorem restore_eval (P : Pf.Mat n K) {v : SO.Vec n K} (hv : alt = true → v = 0) :
    (evalMatrix (K := K) (SO.operator alt P v)).comp (restore K n alt) = Pf.evaluation K P v := by
  let T := variableMatrix (Index n alt) K
  let φ := evalMatrix (K := K) (SO.operator alt P v)
  have hm := SO.matrix_map T φ.toRingHom
  have hw := SO.vector_map T φ.toRingHom
  have ht : T.map φ = SO.operator alt P v := variableMatrix_eval _
  obtain ⟨hP,hV⟩ := SO.recover_pair P hv
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,ht,hP,hV] at hm hw
  change φ.comp (Pf.evaluation K (SO.matrix T) (SO.vector T)) = _
  rw [Pf.eval_comp,hm,hw]

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
