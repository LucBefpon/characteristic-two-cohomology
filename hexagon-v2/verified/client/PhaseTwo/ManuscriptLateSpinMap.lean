import PhaseTwo.ManuscriptLateSpinSpecial

/-! # Corollaries 12.4 and 12.5, the vector covering morphism on all test algebras -/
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

open Minors (Letter)
open CharTwo.ExtensionA204.ConcreteExamples
variable {r : ℕ} {p : Pf.Mat n K} {w : SO.Vec n K}
open CharTwo.AstraSprint.Lines
open Spin (parameter Cover equation)
open SO (RankPoint Locus locusIdeal)
open Pf (Polys evaluation)
open SO (Index Tail)
open Algebra.TensorProduct
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
open scoped TensorProduct

theorem coeff_comul (i j : Index n alt) :
    G.Δ (M.coeff i j) = ∑ k, M.coeff i k ⊗ₜ[K] M.coeff k j := by
  apply M.sep.specialize_ext
  intro y
  apply M.sep
  intro x
  have ht (t : A ⊗[K] A) : x.eval (specialize A y t) = productMap x.eval y.eval t := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add,map_add,hs,ht,map_add]
    | tmul a b => rw [specialize_simple,map_smul,smul_eq_mul,mul_comm,productMap_apply_tmul]
  rw [ht,← Point.mul_eval,ht,map_sum]
  change M.action (x*y) i j = _
  rw [M.action_mul,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => (productMap_apply_tmul _ _ _ _).symm

theorem at_mul (g h : G.Point R) : M.atPoint (g*h) = M.atPoint g * M.atPoint h := by
  ext i j
  simp only [atPoint,Matrix.mul_apply,Matrix.map_apply,Point.mul_eval,M.coeff_comul,map_sum,
    productMap_apply_tmul]

def vectorHom : G.Point R →* SO.End n alt R where
  toFun := M.atPoint
  map_one' := M.at_one
  map_mul' := M.at_mul

theorem natural (g : G.Point R) (p : R →ₐ[K] S) :
    M.vectorHom (Point.extend p g) = (M.vectorHom g).map p := by
  ext
  rfl

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
