import PhaseTwo.CartanEnd
import PhaseTwo.CartanChart
import PhaseTwo.GaloisCommutantMinimal

/-! # Intrinsic idempotents of a form of the height-graded Cartan algebra -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing R] [Algebra K R]
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
open HeightField

omit [CharP E 2] in
theorem preserves_iff (E : Type) [Field E] [Algebra K E] (D : Submodule K R)
    (T : Module.End K R) :
    (∀ x, x ∈ D.baseChange E → T.baseChange E x ∈ D.baseChange E) ↔
      (∀ x, x ∈ D → T x ∈ D) := by
  constructor
  · intro h x hx
    apply (GaloisProjection.one_mem E D _).mp
    rw [← LinearMap.baseChange_tmul]
    exact h _ ((GaloisProjection.one_mem E D _).mpr hx)
  rintro h _ ⟨x,rfl⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add]
    exact (D.baseChange E).add_mem hx hy
  | tmul c x =>
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem c (h _ x.property)

namespace Chart
variable (u : Chart X J P d)
variable [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist} (hs : UpperField.Matches F σ)

theorem commutant : (u.system red hs).Commutant (endomorphisms X J) := by
  intro T
  change T ∈ endomorphisms X J ↔ ∃ c : d.Λ → E,
    ∀ i, (project u.iso i).comp (T.baseChange E) = c i • project u.iso i
  rw [mem_endomorphisms,← diagonal_iff u.iso (red.extendField E) hs,
    twist_iff (red.extendField E).smooth u.factor,scalar_iff X E]
  exact and_congr_right fun _ => forall_congr' fun m => (preserves_iff E (J m) T).symm

variable [FiniteDimensional K E] [IsGalois K E]

theorem minimal (T : Module.End K R) :
    GaloisBlock.System.Minimal (endomorphisms X J) T ↔
      ∃! a, T = (u.system red hs).projection a :=
  (u.system red hs).minimal_unique (u.commutant red hs) T

theorem minimal_projection (a : (u.system red hs).Index) :
    GaloisBlock.System.Minimal (endomorphisms X J) ((u.system red hs).projection a) :=
  (u.system red hs).projection_minimal (u.commutant red hs) a

end Chart
end
end PhaseTwo.WeightBlock
