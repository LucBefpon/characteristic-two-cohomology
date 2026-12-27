import PhaseTwo.ManuscriptEmbeddingChartAction

/-!
# Simultaneous bounds on regular functions and all their translates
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

structure Envelope (X : G.AlgebraAction R) (L : Submodule K E) : Prop where
  finite : L.FG
  ordinary_mem : L ≤ (ordinary K R E).toSubmodule
  stable : ∀ g, ∀ x ∈ L, translate X E g x ∈ L
  products : Gaussian L

theorem fg_mono {U V : Submodule K E} (h : U ≤ V) (hf : V.FG) : U.FG := by
  let := Module.Finite.iff_fg.mpr hf
  exact Module.Finite.iff_fg.mp
    (Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h))

def inside (X : G.AlgebraAction R) (L : Submodule K E) : Submodule K E where
  carrier := {x | ∀ g, translate X E g x ∈ L}
  add_mem' := fun a b g => by rw [map_add];exact L.add_mem (a g) (b g)
  zero_mem' := fun g => by rw [map_zero];exact L.zero_mem
  smul_mem' := fun r _ h g => by rw [map_smul];exact L.smul_mem r (h g)

theorem inside_le (X : G.AlgebraAction R) (L : Submodule K E) : inside X L ≤ L := by
  intro x hx
  have h : translate X E 1 x ∈ L := hx 1
  rwa [translate_one] at h

theorem inside_gauss {L : Submodule K E} (h : Gaussian L) : Gaussian (inside X L) := by
  intro p q hm i j g
  let a := translate X E g
  have ht (n : ℕ) : (p.map a * q.map a).coeff n ∈ L := by
    rw [← Polynomial.map_mul,Polynomial.coeff_map]
    exact hm n g
  have hs := h _ _ ht i j
  rw [Polynomial.coeff_map,Polynomial.coeff_map] at hs
  rw [map_mul]
  exact hs

theorem inside_envelope [Algebra.FiniteType K R] [IsIntegrallyClosed R]
    {L : Submodule K E} (hf : L.FG) (h : Gaussian L) :
    Envelope X (inside X (L ⊓ (ordinary K R E).toSubmodule)) := by
  refine ⟨fg_mono ((inside_le _ _).trans inf_le_left) hf,(inside_le _ _).trans inf_le_right,
    ?_,inside_gauss ?_⟩
  · intro g x hx u
    rw [← translate_mul]
    exact hx _
  · exact fun p q hp i j => ⟨h p q (fun n => (hp n).1) i j,
      ordinary_gauss p q (fun n => (hp n).2) i j⟩

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
