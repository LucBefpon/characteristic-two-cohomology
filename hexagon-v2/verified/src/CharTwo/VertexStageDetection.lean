import CharTwo.VertexStageDimension
import CharTwo.VertexStageColimit
import CharTwo.VertexStageContra

/-!
# Detection of the dual limit at a finite stage

For a fixed internal degree with finite-dimensional local cohomology,
all sufficiently late stages surject onto local cohomology. Dually,
restriction to any of these stages is injective.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct AffineGroup
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {U : IndexedAlgebra K R ℤ}
    {n : ℕ} {j p : ℤ}

theorem eventual_surjection (U : IndexedAlgebra K R ℤ) (n : ℕ) (j : ℤ)
    [Module.Finite K (LocalCohomology U n j)] :
    ∃ k, ∀ m ≥ k, Function.Surjective (inclusion U m n j) := by
  obtain ⟨d,v,hv⟩ := Module.Finite.exists_fin (R := K) (M := LocalCohomology U n j)
  choose k z hz using fun i => represent (v i)
  refine ⟨∑ i, k i,fun m hm => LinearMap.range_eq_top.mp (top_unique ?_)⟩
  rw [← hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hi : k i ≤ m := (Finset.single_le_sum (f := k)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hm
  exact ⟨transition U hi n j (z i),(compatible hi (z i)).trans (hz i)⟩

def coordinate (U : IndexedAlgebra K R ℤ) (m n : ℕ) (p : ℤ) :
    LimitDual U n p →ₗ[K] Module.Dual K (Piece U m n (-p)) where
  toFun x := x.val m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinate_apply (m : ℕ) (w : LimitDual U n p) :
    coordinate U m n p w = w.val m := rfl

theorem coordinate_dual (m : ℕ) (w : Omega U n p) :
    coordinate U m n p (dualEquiv U n p w) = (inclusion U m n (-p)).dualMap w := rfl

theorem coordinate_map {m k : ℕ} (e : m ≤ k) (w : LimitDual U n p) :
    (transition U e n (-p)).dualMap (coordinate U k n p w) = coordinate U m n p w :=
  LinearMap.ext fun x => w.property e x

theorem detection (U : IndexedAlgebra K R ℤ) (n : ℕ) (p : ℤ)
    [Module.Finite K (LocalCohomology U n (-p))] :
    ∃ k, ∀ m ≥ k, Function.Injective (coordinate U m n p) := by
  obtain ⟨k,hk⟩ := eventual_surjection U n (-p)
  refine ⟨k,fun m hm => ?_⟩
  intro x y h
  obtain ⟨w,rfl⟩ := (dualEquiv U n p).surjective x
  obtain ⟨z,rfl⟩ := (dualEquiv U n p).surjective y
  rw [coordinate_dual,coordinate_dual] at h
  exact congrArg (dualEquiv U n p) (LinearMap.dualMap_injective_of_surjective (hk m hm) h)

theorem finite_top (U : IndexedAlgebra K R ℤ) {D : ℕ} {q : ℤ}
    {w : Omega U D q} (hw : Generates w) (hf : ∀ i, Module.Finite K (U.space i)) (j : ℤ) :
    Module.Finite K (LocalCohomology U D j) := by
  let := hf (-j-q)
  have h := Module.Finite.equiv (hw.equiv (-j-q))
  rw [sub_add_cancel] at h
  let : Module.Finite K (Module.Dual K (LocalCohomology U D j)) := by
    rw [←neg_neg j]
    exact h
  exact finite_of_dual

end
end CharTwo.Canonical.Stage
