import PhaseTwo.ManuscriptEmbeddingChartInterpolation

/-!
# Removing one common polynomial factor from a family of sections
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

open Polynomial Submodule.IsPrincipal

variable {ι : Type} {o : ι} {r : ι → Polynomial E} {a : E}

structure Primitive (r : ι → Polynomial E) (a : E) (d : Polynomial E)
    (u : ι → Polynomial E) : Prop where
  start : d.eval 0 = a
  divides : ∀ x, r x = u x * d
  minimal : d ∈ Ideal.span (Set.range r)
  nz : d ≠ 0

theorem primitive {o : ι} (h : (r o).eval 0 = a) (ha : a ≠ 0) :
    ∃ d u, Primitive r a d u := by
  let I := Ideal.span (Set.range r)
  let e := generator I
  have he (x : ι) : e ∣ r x := (mem_iff_generator_dvd I).mp (Ideal.subset_span ⟨x,rfl⟩)
  have h0 : e.eval 0 ≠ 0 := by
    obtain ⟨q,hq⟩ := he o
    intro hz
    rw [hq,eval_mul,hz,zero_mul] at h
    exact ha h.symm
  let c := a / e.eval 0
  have hc : c ≠ 0 := div_ne_zero ha h0
  let d := Polynomial.C c * e
  have hd : d.eval 0 = a := by rw [show d = _ from rfl,eval_mul,eval_C,div_mul_cancel₀ _ h0]
  have ht (x : ι) : ∃ z : Polynomial E, r x = z*d := by
    obtain ⟨w,hw⟩ := he x
    refine ⟨w * Polynomial.C c⁻¹,?_⟩
    dsimp only [d]
    rw [hw,mul_assoc,←mul_assoc (Polynomial.C _),←map_mul,inv_mul_cancel₀ hc,map_one,one_mul,
      mul_comm]
  choose u hu using ht
  exact ⟨d,u,hd,hu,I.mul_mem_left _ (generator_mem I),fun hz =>
    ha (hd.symm.trans (by rw [hz,eval_zero]))⟩

theorem Primitive.reduce {d : Polynomial E} {u : ι → Polynomial E} (h : Primitive r a d u)
    (o : ι) {z : Polynomial E} (hz : ∀ x, r o ∣ r x * z) : u o ∣ z := by
  have hd : ∀ w ∈ Ideal.span (Set.range r), r o ∣ w*z := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ hw => obtain ⟨x,rfl⟩ := hw;exact hz x
    | zero => rw [zero_mul]; exact dvd_zero _
    | add p q _ _ hp hq => rw [add_mul];exact dvd_add hp hq
    | smul c p _ hp => rw [smul_eq_mul,mul_assoc];exact dvd_mul_of_dvd_right hp _
  have he := hd d h.minimal
  rw [h.divides,mul_comm (u o)] at he
  exact (mul_dvd_mul_iff_left h.nz).mp he

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
