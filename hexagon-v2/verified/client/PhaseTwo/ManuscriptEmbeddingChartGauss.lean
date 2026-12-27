import PhaseTwo.ManuscriptEmbeddingChartGaussLocal

/-!
# Coefficient products are integral over a normal domain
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

open Polynomial
variable {T : Subalgebra K E} [IsFractionRing T E] [IsNoetherianRing T] [IsIntegrallyClosed T]

omit [IsNoetherianRing T] [IsIntegrallyClosed T] in
theorem clear_coeff (T : Subalgebra K E) [IsFractionRing T E] (p : Polynomial E) :
    ∃ (a : T) (f : Polynomial T), (a : E) ≠ 0 ∧ ∀ i, (f.coeff i : E) = (a : E) * p.coeff i := by
  obtain ⟨a,ha,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors T) p
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at he
  refine ⟨a,IsLocalization.integerNormalization (nonZeroDivisors T) p,?_,fun i => ?_⟩
  · exact (map_ne_zero_iff (algebraMap T E) (IsFractionRing.injective T E)).mpr
      (nonZeroDivisors.ne_zero ha)
  · have hh := congrArg (fun g : Polynomial E => g.coeff i) he
    rw [coeff_map,coeff_C_mul] at hh
    exact hh

theorem gauss {p q : Polynomial E} (h : ∀ n, (p*q).coeff n ∈ T) (i j : ℕ) :
    p.coeff i * q.coeff j ∈ T := by
  obtain ⟨a,f,ha,hf⟩ := clear_coeff T p
  obtain ⟨b,g,hb,hg⟩ := clear_coeff T q
  let u := algebraMap T E
  have hm (x : T) (f : Polynomial T) (p : Polynomial E)
      (hx : ∀ i, (f.coeff i : E) = (x : E) * p.coeff i) :
      f.map u = Polynomial.C (x : E) * p := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    rw [coeff_map,coeff_C_mul]
    exact hx n
  have hd (n : ℕ) : a*b ∣ (f*g).coeff n := by
    refine ⟨⟨_,h n⟩,?_⟩
    apply Subtype.ext
    change u ((f*g).coeff n) = (↑(a*b) : E) * (p*q).coeff n
    rw [← coeff_map,Polynomial.map_mul,hm a f p hf,hm b g q hg,mul_mul_mul_comm,
      ←map_mul,coeff_C_mul,Subalgebra.coe_mul]
  apply no_poles
  intro P hp
  obtain ⟨c,hc,w,hw⟩ := local_dvd hp hd i j
  refine ⟨c,hc,?_⟩
  have he := congrArg Subtype.val hw
  dsimp only [Subalgebra.coe_mul] at he
  rw [hf,hg,mul_mul_mul_comm (a : E),mul_left_comm] at he
  rw [mul_left_cancel₀ (mul_ne_zero ha hb) he]
  exact w.property

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
