import PhaseTwo.ManuscriptOrbitCentral
import PhaseTwo.ManuscriptLateReduced
import PhaseTwo.ChartGroup

/-! # Theorem 12.6, central translation on the reduced fixed locus

The coefficient argument makes the stability under the two-torsion
of the center valid for arbitrary points of the reduced involution
locus over arbitrary test algebras. Both points in the multiplication
may be infinitesimal.
-/
namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup
open PhaseTwo.DerivedCover PhaseTwo.ManuscriptOrbit
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] {G : AffineGroup K A} {x z : G.Point R}

/-- The point factors through the reduced involution subscheme. -/
def OnLocus (x : G.Point R) : Prop :=
  ∃ u : G.Involutions →ₐ[K] R, u.comp (Inversion.restrict G.σ) = x.eval

theorem OnLocus.iff : OnLocus x ↔ ∀ a, Inversion.restrict G.σ a = 0 → x.eval a = 0 := by
  constructor
  · rintro ⟨u,hu⟩ a ha
    rw [← hu,AlgHom.comp_apply,ha,map_zero]
  intro h
  exact ⟨Ideal.Quotient.liftₐ _ x.eval
    (fun a ha => h a (Ideal.Quotient.eq_zero_iff_mem.mpr ha)),rfl⟩

theorem OnLocus.square (h : OnLocus x) : x^2 = 1 := by
  obtain ⟨u,hu⟩ := h
  have he : Point.extend u G.universalI = x := Point.ext hu
  rw [← he,← map_pow,G.universalI_sq,map_one]

theorem onLocus_of_reduced (h : IsReduced (A ⧸ Inversion.equations G.σ))
    (hx : x^2 = 1) : OnLocus x := by
  apply OnLocus.iff.mpr
  intro a ha
  have hm : a ∈ Inversion.equations G.σ := by
    obtain ⟨n,hn⟩ := (Inversion.restrict_eq_zero _).mp ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact IsNilpotent.eq_zero ⟨n,by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩
  exact (raw_group_test x).mpr hx hm

variable [Algebra.FiniteType K A] [IsAlgClosed K]

theorem onLocus_ext {a : A} (h : ∀ g : G.Point K, g^2 = 1 → g.eval a = 0) :
    Inversion.restrict G.σ a = 0 := by
  let := Inversion.locus_reduced G.σ
  apply Chart.detects (K := K)
  intro p
  exact h (Point.extend p G.universalI) (by rw [← map_pow,G.universalI_sq,map_one])

theorem translate_point [CharP K 2] (hs : Semisimple G) (hc : SimplyConnected G)
    (hz : z ∈ SchemeCenter.points G R) (h₂ : z^2 = 1) (hx : OnLocus x) :
    OnLocus (z*x) := by
  apply OnLocus.iff.mpr
  intro a ha
  have hs' (l : R →ₗ[K] K) : x.eval (slice (l.comp z.eval.toLinearMap) (G.Δ a)) = 0 := by
    apply OnLocus.iff.mp hx
    apply onLocus_ext
    intro g hg
    rw [coefficient_translate]
    obtain ⟨u,hu⟩ := central_translation hs hc hz h₂ g hg
    change u.comp (Inversion.restrict G.σ) = (z * base R g).eval at hu
    have he : (z * base R g).eval a = 0 := by rw [← hu,AlgHom.comp_apply,ha,map_zero]
    rw [he,map_zero]
  let P := (x.eval.toLinearMap.lTensor R).comp (z.eval.toLinearMap.rTensor A)
  have ht : P (G.Δ a) = 0 := by
    apply slice_ext
    intro l
    rw [map_zero,LinearMap.comp_apply,← slice_natural,slice_map]
    exact hs' l
  have he (t : A ⊗[K] A) : productMap z.eval x.eval t =
      productMap (AlgHom.id K R) (AlgHom.id K R) (P t) := by
    induction t using TensorProduct.inductionOn with
    | add b c hb hc => rw [map_add,map_add,hb,hc,map_add]
    | tmul b c =>
      rw [productMap_apply_tmul,LinearMap.comp_apply,LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul,productMap_apply_tmul]
      rfl
  rw [Point.mul_eval,he,ht,map_zero]

end
end PhaseTwo.ManuscriptLate
