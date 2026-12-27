import PhaseTwo.ManuscriptEmbeddingChartOrder
import PhaseTwo.ManuscriptPicardGauss
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Normalizing the denominator along a path at a point of the chart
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

variable {V : Subalgebra K E} {x b : E} [Infinite K]

def AtOrigin (X : G.AlgebraAction R) (γ : K → G.Point K) (V : Subalgebra K E)
    (x : E) : Prop :=
  ∃ d n : Polynomial V, d.eval 0 = 1 ∧ ∀ t : K,
    translate X E (γ t) x * (d.map (algebraMap V E)).eval (algebraMap K E t) =
      (n.map (algebraMap V E)).eval (algebraMap K E t)

theorem Motion.polynomial (h : Motion X E γ) (hx : x ∈ ordinary K R E)
    (hv : ∀ g, translate X E g x / b ∈ V) :
    ∃ f : Polynomial V, ∀ t : K, (f.map (algebraMap V E)).eval (algebraMap K E t) =
      translate X E (γ t) x / b := by
  obtain ⟨p,hp⟩ := h.regular x hx
  let q := p * Polynomial.C b⁻¹
  have he (t : K) : q.eval (algebraMap K E t) = translate X E (γ t) x / b := by
    rw [show q = _ from rfl,eval_mul,eval_C,hp,div_eq_mul_inv]
  have hu (t : K) : q.eval (algebraMap K E t) ∈ V.toSubmodule := by
    rw [he];exact hv _
  have hh : q ∈ Polynomial.lifts (algebraMap V E) :=
    q.lifts_iff_coeff_lifts.mpr fun n => ⟨⟨_,coeff_in hu n⟩,rfl⟩
  obtain ⟨d,hd⟩ := q.lifts_iff_set_range.mp hh
  exact ⟨d,fun t => by rw [hd,he]⟩

theorem Motion.atOrigin (h : Motion X E γ) (hb : b ≠ 0) (h₀ : b ∈ ordinary K R E)
    (hx : x*b ∈ ordinary K R E) (hd : ∀ g, translate X E g b / b ∈ V)
    (hn : ∀ g, translate X E g (x*b) / b ∈ V) : AtOrigin X γ V x := by
  obtain ⟨d,hd⟩ := h.polynomial h₀ hd
  obtain ⟨n,hn⟩ := h.polynomial hx hn
  have ht := hd 0
  rw [map_zero,h.start,translate_one,div_self hb,ManuscriptPicard.eval_zero_map] at ht
  exact ⟨d,n,Subtype.ext (show (↑(d.eval 0) : E) = 1 from ht),
    fun t => by rw [hd,hn,map_mul,mul_div_assoc]⟩

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
