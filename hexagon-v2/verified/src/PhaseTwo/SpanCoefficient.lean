import PhaseTwo.SpanSingle
import PhaseTwo.SpanAdjoin

/-! # Differentials of adjoint matrix coefficients at the identity -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


def matrix (v : G.lie) (l : Module.Dual K G.lie) : A :=
  localOrbit v (G.model.linear l) - algebraMap K A (l v)

omit [IsAlgClosed K] in
theorem matrix_eval (v : G.lie) (l : Module.Dual K G.lie) (g : G.Point K) :
    g.eval (matrix v l) = l (localAd g v - v) := by
  rw [matrix,map_sub,localOrbit_eval,G.model.atVector_linear,AlgHom.commutes,
    Algebra.algebraMap_self_apply,map_sub]

omit [IsAlgClosed K] in
theorem matrix_zero (v : G.lie) (l : Module.Dual K G.lie) :
    G.ε (matrix v l) = 0 := by
  simpa only [Point.one_eval,Algebra.algebraMap_self_apply,localAd_one,sub_self,map_zero]
    using matrix_eval v l 1

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem vanish_scalar (w : G.lie) (c : K) : w.val.lin (algebraMap K A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,((mem_lie _).mp w.property).one,smul_zero]

theorem matrix_root (v : G.lie) (l : Module.Dual K G.lie) (q : F.Parameter a) :
    q.vector.val.lin (matrix v l) = l (G.model.ad q.vector v) := by
  obtain ⟨u,rfl⟩ := G.jetCovector_surjective l
  rw [matrix,map_sub,vanish_scalar,sub_zero,Parameter.vector_apply,G.model.ad_symm,
    ← Parameter.term_one]
  change (q.path.eval _).coeff 1 = (q.term v 1).val.lin u
  rw [Parameter.term_apply]
  congr 2
  apply Polynomial.funext
  intro t
  rw [← Point.specializeAt_eval,Parameter.path_at,localOrbit_eval,G.model.atVector_linear,
    Parameter.series_eval]
  rfl

omit [IsAlgClosed K] in
theorem matrix_toral {v w : G.lie} (hv : F.T.Weight a v) (l : Module.Dual K G.lie)
    (hw : w ∈ subgroupLie F.T.τ.range) :
    w.val.lin (matrix v l) = l (G.model.ad w v) := by
  rw [matrix,map_sub,vanish_scalar,sub_zero,F.T.tangent_ad hw hv,map_smul,smul_eq_mul,mul_comm,
    ← smul_eq_mul,F.T.dChar_apply,← map_smul]
  apply F.T.tangent_restrict hw
  intro t
  rw [localOrbit_eval,G.model.atVector_linear,hv t,map_smul,map_smul,F.T.charLift_eval,
    smul_eq_mul,smul_eq_mul,mul_comm]

end
end PhaseTwo.Span
