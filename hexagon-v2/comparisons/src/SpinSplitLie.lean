import SpinIdentityComponent
import PhaseTwo.ChartVelocity

/-!
# The Lie algebra of the represented group and the printed operator

Read a derivation on the universal matrix. The image consists exactly of
the release predicate SO.Lie. Uniqueness holds for the pair of alternating
matrix and last row, with the row zero in the even case.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.DualTest CharTwo.Symbol.Jets
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Index End Vec)
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {n : ℕ} {alt : Bool}

def ofSlope (g : G.Point (Trunc K 2)) (h : Point.extend (DualTest.origin K K) g = 1) :
    G.lie := by
  have hd := slope_derives g
  rw [h] at hd
  exact ⟨Dual.ofLin G ((DualTest.slope K K).comp g.eval.toLinearMap),hd⟩

variable [CharP K 2]

def lieMatrix : (ambient K n alt).lie →ₗ[K] End n alt K where
  toFun x := Matrix.of fun i j => x.val.lin (entry K n alt i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lieMatrix_dual (x : (ambient K n alt).lie) :
    matrix (DualTest.point (lie_derives x)) = identityPlus (lieMatrix x) := by
  ext i j
  rw [matrix_entry,identityPlus_apply (K := K)]
  have h : (ambient K n alt).ε (entry K n alt i j) = (1 : End n alt K) i j :=
    congrArg (fun a : End n alt K => a i j) (map_one (matrix (K := K) (R := K)))
  change cut K 2 ((DualTest.direction (lie_derives x)).first (entry K n alt i j)) = _
  rw [Symbol.Direction.first,h]
  rfl

theorem lieMatrix_injective : Function.Injective (lieMatrix (K := K) (n := n) (alt := alt)) := by
  intro x y he
  exact Chart.step_injective (matrix_injective (by rw [Chart.step,Chart.step,lieMatrix_dual,lieMatrix_dual,he]))

theorem lieMatrix_lie (x : (ambient K n alt).lie) : SO.Lie (lieMatrix x) := by
  rw [SO.Lie,← lieMatrix_dual]
  exact (matrix_orthogonal _).1

theorem lieMatrix_range (T : End n alt K) :
    (∃ x : (ambient K n alt).lie, lieMatrix x = T) ↔ SO.Lie T := by
  constructor
  · rintro ⟨x,rfl⟩
    exact lieMatrix_lie x
  intro h
  let := (DualTest.origin K K).toRingHom.domain_nontrivial
  let := charP_of_injective_algebraMap (algebraMap K (Trunc K 2)).injective 2
  have he : SO.Orthogonal (identityPlus T) := (equations_of_preserves h).orthogonal
  obtain ⟨g,hg⟩ := (matrix_range (K := K) _).mpr he
  have ho : Point.extend (DualTest.origin K K) g = 1 := by
    apply matrix_injective
    rw [matrix_extend,hg,origin_identityPlus,map_one]
  refine ⟨ofSlope g ho,?_⟩
  change (matrix g).map (DualTest.slope K K) = T
  rw [hg,slope_identityPlus]

def pPart : (ambient K n alt).lie →ₗ[K] Sp.M n K where
  toFun x := SO.matrix (lieMatrix x)
  map_add' x y := by rw [map_add,SO.matrix,SO.rows,Matrix.add_mul]; rfl
  map_smul' u x := by rw [map_smul,SO.matrix,SO.rows,Matrix.smul_mul]; rfl

def vPart : (ambient K n alt).lie →ₗ[K] Vec n K where
  toFun x := SO.vector (lieMatrix x)
  map_add' x y := by
    rw [map_add]
    cases alt
    · simp only [SO.vector,SO.rows,Matrix.add_mul]; rfl
    exact (add_zero _).symm
  map_smul' u x := by
    rw [map_smul]
    cases alt
    · simp only [SO.vector,SO.rows,Matrix.smul_mul]; rfl
    exact (smul_zero _).symm

theorem entries (x : (ambient K n alt).lie) :
    Pf.Alternating (pPart x) ∧ (alt = true → vPart x = 0) ∧
      SO.operator alt (pPart x) (vPart x) = lieMatrix x := by
  obtain ⟨p,v,hp,hv,he⟩ := (SO.lie_coordinates _).mp (lieMatrix_lie x)
  obtain ⟨h₁,h₂⟩ := SO.recover_pair p hv
  change Pf.Alternating (SO.matrix (lieMatrix x)) ∧ (alt = true → SO.vector (lieMatrix x) = 0) ∧
      SO.operator alt (SO.matrix (lieMatrix x)) (SO.vector (lieMatrix x)) = lieMatrix x
  rw [← he,h₁,h₂]
  exact ⟨hp,hv,rfl⟩

theorem entries_ext {x y : (ambient K n alt).lie} (hp : pPart x = pPart y)
    (hv : vPart x = vPart y) : x = y := by
  apply lieMatrix_injective
  rw [← (entries x).2.2,← (entries y).2.2,hp,hv]

theorem bound_from_coordinates [Algebra.FiniteType K A]
    {W : Type} [AddCommGroup W] [Module K W]
    (u : (ambient K n alt).lie →ₗ[K] W) (v : G.lie →ₗ[K] W)
    (hu : Function.Injective u) (hv : ∀ x, ∃ y, v y = u x) :
    Module.finrank K (ambient K n alt).lie ≤ Module.finrank K G.lie := by
  let := finite K n alt
  let := (ambient K n alt).finite_lie
  let := G.finite_lie
  have hl : u.range ≤ v.range := by
    rintro _ ⟨x,rfl⟩
    exact hv x
  exact calc
    _ = Module.finrank K u.range := (LinearEquiv.ofInjective u hu).finrank_eq
    _ ≤ Module.finrank K v.range := Submodule.finrank_mono hl
    _ ≤ _ := LinearMap.finrank_range_le v

end
end PhaseTwo.ManuscriptLate.SpinComparison
