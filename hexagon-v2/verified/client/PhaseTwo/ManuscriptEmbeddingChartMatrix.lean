import PhaseTwo.ManuscriptEmbeddingChartFunctions

/-!
# Regular matrices and their determinants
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

def applyAt (v : V) : (V →ₗ[K] W) →ₗ[K] W where
  toFun u := u v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem regular_matrix (B : Matrix ι ι A) :
    Lift.Regular (fun g : G.Point K => g.eval.toRingHom.mapMatrix B) := by
  have he : (fun g : G.Point K => g.eval.toRingHom.mapMatrix B) = fun g =>
      ∑ i, ∑ j, g.eval (B i j) • (Matrix.single i j (1 : K)) := by
    funext g
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [he]
  apply Lift.Regular.sum
  intro i
  apply Lift.Regular.sum
  intro j
  exact (const_fun _).smul _

theorem matrix_of_regular (h : Lift.Regular P) :
    ∃ B : Matrix ι ι A, ∀ g : G.Point K,
      g.eval.toRingHom.mapMatrix B = LinearMap.toMatrixAlgEquiv e (P g) := by
  have he (i j : ι) : ∃ a : A, ∀ g, g.eval a = e.repr (P g (e j)) i :=
    (h.map (applyAt (e j))).coeff (e.coord i)
  choose b hb using he
  refine ⟨Matrix.of b,fun g => ?_⟩
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply]
  exact hb i j g

include e in
theorem determinant (h : Lift.Regular P) :
    ∃ a : A, ∀ g, g.eval a = LinearMap.det (P g) := by
  obtain ⟨B,hB⟩ := matrix_of_regular e h
  exact ⟨B.det,fun g => by
    change g.eval.toRingHom B.det = _
    rw [RingHom.map_det,hB]
    exact LinearMap.det_toMatrix e _⟩

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
