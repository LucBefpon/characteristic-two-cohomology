import PhaseTwo.ManuscriptEmbeddingChartCancellation
import PhaseTwo.ManuscriptEmbeddingChartDual

/-!
# Normality of the ambient chart makes every primitive coefficient regular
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

variable {L M N : Submodule K E} {T : Subalgebra K E} {b : E}

variable {u r : M → Polynomial E} {d₀ : Polynomial E}

variable [Infinite K]

theorem Along.at_point {V : Subalgebra K E} [IsFractionRing V E] [IsNoetherianRing V]
    [IsIntegrallyClosed V] (h : Along X γ M b u r d₀)
    (hv : ∀ x : M, AtOrigin X γ V (x : E)) (x : M) (i : ℕ) : (u x).coeff i ∈ V := by
  obtain ⟨p,hp⟩ := h.regular_base hv
  obtain ⟨d,n,hd,he⟩ := hv x
  let f := algebraMap V E
  have hf : u x * d.map f = (p*n).map f := by
    apply ext_poly (K := K)
    intro t
    rw [Polynomial.map_mul,eval_mul,eval_mul,h.ratio,mul_assoc,he,hp]
  have hm (j : ℕ) : (u x * d.map f).coeff j ∈ V := by
    rw [hf,coeff_map];exact ((p*n).coeff j).property
  have h0 : (d.map f).coeff 0 = 1 := by
    rw [coeff_map,coeff_zero_eq_eval_zero,hd,map_one]
  have ht := gauss hm i 0
  rwa [h0,mul_one] at ht

variable [IsDomain R] [CharP R 2] [IsNoetherianRing T] [IsIntegrallyClosed T] [IsFractionRing T E]

theorem Along.regular (h : Along X γ M b u r d₀) (hb : Boundary X T) (hp : Pair T L M N b)
    (x : M) (i : ℕ) : (u x).coeff i ∈ T := by
  apply no_poles
  intro P hP
  obtain ⟨V,I,hs,hv⟩ := h.move.local_data hb hP
  have hf := field_stalk hs
  have hmem : (u x).coeff i ∈ V := by
    obtain ⟨_,_,_,_,_,rfl⟩ := hs
    let := IsLocalization.isNoetherianRing P.primeCompl V inferInstance
    let := isIntegrallyClosed_of_isLocalization V _ P.primeCompl_le_nonZeroDivisors
    exact h.at_point (V := V) (fun w => hv w (hp.regular w.property)) x i
  obtain ⟨y,a,hy,he⟩ := hs.present hmem
  exact ⟨y,hy,by rw [mul_comm];exact he.symm ▸ a.property⟩

theorem Along.closed (h : Along X γ M b u r d₀) (hb : Boundary X T)
    (hl : Envelope X L) (hp : Pair T L M N b) (x : M) : (u x).eval 1 ∈ M :=
  eval_one_in (fun i => hp.full _ (h.regular hb hp x i) (h.in_bound hl hp x i))

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
