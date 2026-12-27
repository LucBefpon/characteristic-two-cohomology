import PhaseTwo.ManuscriptEmbeddingChartPrimitive

/-!
# Moving a system of sections along a path in the group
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

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

open Polynomial
variable {γ : K → G.Point K}

structure Motion (X : G.AlgebraAction R) (E : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] (γ : K → G.Point K) : Prop where
  start : γ 0 = 1
  regular : ∀ x ∈ ordinary K R E, ∃ p : Polynomial E, ∀ t : K,
    p.eval (algebraMap K E t) = translate X E (γ t) x

def Moves (X : G.AlgebraAction R) (γ : K → G.Point K) (x : E) (p : Polynomial E) : Prop :=
  ∀ t : K, p.eval (algebraMap K E t) = translate X E (γ t) x

theorem Motion.zero (h : Motion X E γ) {x : E} {p : Polynomial E} (hp : Moves X γ x p) :
    p.eval 0 = x := by
  simpa only [map_zero,h.start,translate_one] using hp 0

variable {M : Submodule K E} {b : E} {r u : M → Polynomial E} {d₀ : Polynomial E}

def unitIndex (M : Submodule K E) (h1 : (1 : E) ∈ M) : M := ⟨1,h1⟩

structure Along (X : G.AlgebraAction R) (γ : K → G.Point K) (M : Submodule K E)
    (b : E) (u r : M → Polynomial E) (d₀ : Polynomial E) : Prop where
  move : Motion X E γ
  one : (1 : E) ∈ M
  nz : b ≠ 0
  family : ∀ x : M, Moves X γ ((x : E)*b) (r x)
  column : Primitive r b d₀ u

theorem Along.rep (h : Along X γ M b u r d₀) (x : M) (t : K) :
    (u x).eval (algebraMap K E t) * d₀.eval (algebraMap K E t) =
      translate X E (γ t) x * translate X E (γ t) b := by
  rw [← eval_mul,←h.column.divides,h.family x t,map_mul]

theorem Along.origin (h : Along X γ M b u r d₀) (x : M) : (u x).eval 0 = x := by
  have he := h.move.zero (h.family x)
  rw [h.column.divides,eval_mul,h.column.start] at he
  exact mul_right_cancel₀ h.nz he

theorem Along.denominator (h : Along X γ M b u r d₀) (t : K) :
    (u (unitIndex M h.one)).eval (algebraMap K E t) * d₀.eval (algebraMap K E t) =
      translate X E (γ t) b := by
  simpa only [unitIndex,map_one,one_mul] using h.rep (unitIndex M h.one) t

theorem Along.ratio (h : Along X γ M b u r d₀) (x : M) (t : K) :
    (u x).eval (algebraMap K E t) =
      (u (unitIndex M h.one)).eval (algebraMap K E t) * translate X E (γ t) x := by
  have hn : translate X E (γ t) b ≠ 0 := (map_ne_zero_iff _ (translate X E (γ t)).injective).mpr h.nz
  rw [←h.denominator t] at hn
  apply mul_right_cancel₀ (right_ne_zero_of_mul hn)
  rw [h.rep,mul_right_comm,h.denominator,mul_comm]

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
