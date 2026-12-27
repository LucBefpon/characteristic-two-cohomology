import PhaseTwo.ManuscriptEmbeddingModelRatio
import PhaseTwo.ManuscriptEmbeddingModelCoordinates

/-!
# Normality of an invariant closed subvariety in a standard chart
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {T : Subalgebra K E} [IsIntegrallyClosed T] [IsFractionRing T E] [IsNoetherianRing T]
    {q : T →ₐ[K] S} {D : E →+ E}
    [IsDomain R] [CharP R 2]

theorem eliminate (h : Compatible F X C D) (hb : Boundary X T)
    {a : T} (ha : a ≠ 0) (hdiv : ∀ P : Ideal T, Divisor P → a ∈ P → BDivisor F X P) :
    ∃ n : ℕ, ∀ z ∈ T, iter D n (z * (a : E)⁻¹) ∈ T := by
  suffices ∃ n : ℕ, ∀ e ≥ n, ∀ z ∈ T, iter D e (z * (a : E)⁻¹) ∈ T by
    obtain ⟨n,hn⟩ := this
    exact ⟨n,hn n le_rfl⟩
  apply remove_poles h.extendsMap.linear
  rintro y ⟨hy,hI⟩
  refine ⟨h.chart hb hy,?_⟩
  rw [←Ideal.sInf_minimalPrimes,Ideal.mem_sInf] at hI ⊢
  intro P hp
  have h₀ : (a : E) ≠ 0 := fun h => ha (Subtype.ext h)
  have hm : a ∈ denominators T (a : E)⁻¹ := by
    change (a : E) * (a : E)⁻¹ ∈ T
    rw [mul_inv_cancel₀ h₀];exact T.one_mem
  exact h.divisor (hdiv P (denom_minimal hp) (hp.1.2 hm)) (hI hp) _

theorem normal [IsNoetherianRing R] [IsDomain S] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] (red : G.Reductive) (d : F.Data)
    (h : Compatible F X C D) (h1 : D 1 = 1) (hb : Boundary X T)
    (hs : Function.Surjective q) (hp : InvariantPoint X (RingHom.ker q))
    (hc : Coordinates X q) : IsIntegrallyClosed S := by
  obtain ⟨a,ha,hc',hdiv⟩ := hc.multiplier red d hb
  obtain ⟨n,hn⟩ := eliminate h hb (fun he => ha (by rw [he,map_zero])) hdiv
  apply descend hs ha hc' (iter_linear h.extendsMap.linear n) (iter_one h1 n) _ hn
  have hk : ∀ y ∈ idealSet (RingHom.ker q), D y ∈ idealSet (RingHom.ker q) := by
    rintro y ⟨hy,hi⟩
    exact ⟨h.chart hb hy,h.stable hp hi _⟩
  exact fun _ hy => iter_mem hk n hy

end
end PhaseTwo.ManuscriptEmbedding.Model
