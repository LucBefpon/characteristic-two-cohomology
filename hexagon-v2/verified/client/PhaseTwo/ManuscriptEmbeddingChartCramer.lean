import PhaseTwo.ManuscriptEmbeddingChartMatrix

/-!
# A regular multiple of a projectively determined vector
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {V W Z : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] {v : G.Point K → V} {w : G.Point K → W}
open Module

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Basis ι K V) {P : G.Point K → Module.End K V}

def adj (U : Module.End K V) : Module.End K V :=
  (LinearMap.toMatrixAlgEquiv e).symm ((LinearMap.toMatrixAlgEquiv e U).adjugate)

theorem adj_regular (h : Lift.Regular P) : Lift.Regular (fun g => adj e (P g)) := by
  obtain ⟨B,hB⟩ := matrix_of_regular e h
  have he : (fun g => adj e (P g)) =
      fun g => (LinearMap.toMatrixAlgEquiv e).symm (g.eval.toRingHom.mapMatrix B.adjugate) := by
    funext g
    rw [adj,RingHom.map_adjugate,hB]
  rw [he]
  exact (regular_matrix B.adjugate).map (LinearMap.toMatrixAlgEquiv e).symm.toLinearMap

theorem adj_apply (P : Module.End K V) (v : V) :
    adj e P (P v) = LinearMap.det P • v := by
  let B := LinearMap.toMatrixAlgEquiv e
  have he : adj e P * P = LinearMap.det P • (1 : Module.End K V) := by
    apply B.injective
    rw [map_mul,map_smul,map_one,show B (adj e P) = (B P).adjugate from B.apply_symm_apply _,
      Matrix.adjugate_mul,show (B P).det = _ from LinearMap.det_toMatrix e P]
  rw [← mul_apply_eq_comp,he,LinearMap.smul_apply]
  rfl

include e in
theorem projective_vector (v : V) (h : Lift.Regular P) (h₁ : P 1 = 1)
    (u : G.Point K → V) (hu : ∀ g, u g ≠ 0)
    (hp : ∀ g, ∃ c : K, P g (u g) = c • v) :
    ∃ z : G.Point K → V, Lift.Regular z ∧ z 1 = v ∧ ∀ g, ∃ k : K, z g = k • u g := by
  obtain ⟨a,ha⟩ := determinant e h
  let z := fun g => g.eval a • adj e (P g) v
  refine ⟨z,((adj_regular e h).map (applyAt v)).smul a,?_,fun g => ?_⟩
  · dsimp only [z]
    rw [ha,h₁,map_one,one_smul,adj,map_one,Matrix.adjugate_one,map_one]
    rfl
  obtain ⟨c,hc⟩ := hp g
  have he := adj_apply e (P g) (u g)
  rw [hc,map_smul,←ha] at he
  by_cases hn : c = 0
  · rw [hn,zero_smul] at he
    have hz := (smul_eq_zero.mp he.symm).resolve_right (hu g)
    exact ⟨0,by dsimp only [z];rw [hz,zero_smul,zero_smul]⟩
  have hm := congrArg (fun v => c⁻¹ • v) he
  rw [inv_smul_smul₀ hn] at hm
  exact ⟨g.eval a * (c⁻¹ * g.eval a),by dsimp only [z];rw [hm,smul_smul,smul_smul,mul_assoc]⟩

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
