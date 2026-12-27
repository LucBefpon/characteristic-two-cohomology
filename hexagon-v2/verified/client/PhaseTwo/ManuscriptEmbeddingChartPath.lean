import PhaseTwo.ManuscriptEmbeddingChartRegular

/-!
# Transport of the finite linear system up to a scalar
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

def Transports (M : Submodule K E) (f : E →ₐ[K] E) (a : E) : Prop :=
  a ≠ 0 ∧ ∀ x ∈ M, a * f x ∈ M

theorem along_exists (h : Motion X E γ) (hl : Envelope X L) (hp : Pair T L M N b) :
    ∃ u r d₀, Along X γ M b u r d₀ := by
  have hm (x : M) : ∃ p : Polynomial E, Moves X γ ((x : E)*b) p :=
    h.regular _ (hl.ordinary_mem (hp.products x x.property b hp.mem))
  choose r hr using hm
  have he : (r (unitIndex M hp.one)).eval 0 = b := by
    rw [h.zero (hr _)]
    exact one_mul _
  obtain ⟨d₀,u,hu⟩ := primitive he hp.nz
  exact ⟨u,r,d₀,h,hp.one,hp.nz,hr,hu⟩

variable [Infinite K] [IsDomain R] [CharP R 2] [IsNoetherianRing T]
    [IsIntegrallyClosed T] [IsFractionRing T E]

theorem Motion.lift (h : Motion X E γ) (hb : Boundary X T)
    (hl : Envelope X L) (hp : Pair T L M N b) :
    ∃ a : E, Transports M (translate X E (γ 1)) a := by
  obtain ⟨u,r,d,h⟩ := along_exists h hl hp
  have hn : translate X E (γ 1) b ≠ 0 :=
    (map_ne_zero_iff _ (translate X E (γ 1)).injective).mpr hp.nz
  rw [←h.denominator 1,map_one] at hn
  refine ⟨_,left_ne_zero_of_mul hn,fun x hx => ?_⟩
  have hr := h.ratio ⟨x,hx⟩ 1
  rw [map_one] at hr
  rw [←hr]
  exact h.closed hb hl hp _

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
