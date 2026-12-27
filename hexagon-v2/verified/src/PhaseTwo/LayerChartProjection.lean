import PhaseTwo.LayerChartIdentification
import Mathlib.LinearAlgebra.Projection

/-! # The rational projection for each complete ground isotypic orbit -/

namespace PhaseTwo.LayerChart
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField Isotypic IsotypicStar GaloisLayer FrobeniusAction
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {P Q : Submodule K M}
    {a b : Decomposition V P Q}
variable (a)

def rest (u : a.I) := ⨆ i, ⨆ _ : i ≠ u, a.space i

theorem complementary (u : a.I) : IsCompl (a.space u) (rest a u) := by
  refine ⟨a.indep u,codisjoint_iff.mpr (top_unique ?_)⟩
  rw [← a.full]
  refine iSup_le fun i => ?_
  by_cases h : i = u
  · subst i
    exact le_sup_left
  exact fun x hx => (le_sup_right (a := a.space u) (b := rest a u))
    (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem h hx))

def proj (u : a.I) : Module.End K (Piece P Q) :=
  (a.space u).projection _ (complementary a u)

theorem fixed {u : a.I} {x : Piece P Q} (hx : x ∈ a.space u) : proj a u x = x :=
  Submodule.projection_apply_of_mem_left (complementary a u) hx

theorem away {u v : a.I} (h : u ≠ v) {x : Piece P Q} (hx : x ∈ a.space v) : proj a u x = 0 :=
  Submodule.projection_apply_of_mem_right (complementary a u)
    (Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem h.symm hx))

theorem range (u : a.I) : LinearMap.range (proj a u) = a.space u :=
  Submodule.range_projection (complementary a u)

theorem idem (u : a.I) : (proj a u).comp (proj a u) = proj a u :=
  LinearMap.ext fun _ => fixed a (Submodule.projection_apply_mem (complementary a u) _)

theorem end_ext {f k : Module.End K (Piece P Q)}
    (h : ∀ i, ∀ x ∈ a.space i, f x = k x) : f = k := by
  have he : ⊤ ≤ LinearMap.ker (f-k) := by
    rw [← a.full]
    exact iSup_le fun i x hx => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h i x hx))
  exact LinearMap.ext fun x => sub_eq_zero.mp
    (show f x - k x = 0 from LinearMap.mem_ker.mp (he (Submodule.mem_top (x := x))))

theorem test (u : a.I) : a.pair.layer.TestMap a.pair.layer (proj a u) := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro θ
  suffices h : (a.pair.layer.action θ).comp (proj a u) =
      (proj a u).comp (a.pair.layer.action θ) from LinearMap.congr_fun h
  apply end_ext a
  intro v x hx
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  by_cases h : u = v
  · subst v
    rw [fixed a hx,fixed a (a.stable _ θ _ hx)]
  rw [away a h hx,map_zero,away a h (a.stable _ θ _ hx)]

variable {a}
theorem Identification.projection (p : Identification a b) (u : b.I) :
    proj a (p.e u) = proj b u := by
  apply end_ext b
  intro v x hx
  have hy := (p.space v).ge hx
  by_cases h : u = v
  · subst v
    rw [fixed a hy,fixed b hx]
  rw [away a (show p.e u ≠ p.e v from fun e => h (p.e.injective e)) hy,away b h hx]
end
end PhaseTwo.LayerChart
