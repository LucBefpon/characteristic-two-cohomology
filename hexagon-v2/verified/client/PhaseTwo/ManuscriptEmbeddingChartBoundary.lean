import PhaseTwo.ManuscriptEmbeddingChartLocal

/-!
# Both types of divisors give local path denominators with value one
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

variable {T V : Subalgebra K E} {P : Ideal T} {I : Ideal V}

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

open Polynomial
variable {γ : K → G.Point K}

variable [Infinite K]

theorem Motion.atOrbit (h : Motion X E γ) {Q : Ideal R} (hs : Stalk Q V I)
    (x : E) (hx : x ∈ V) : AtOrigin X γ V x := by
  obtain ⟨b,a,hb,he⟩ := hs.present hx
  obtain ⟨hb',heq⟩ := hs.base b
  have hu := hs.unit ⟨_,hb'⟩ (mt heq.mp hb)
  have hv : IsUnit (algebraMap R E b) := hu.map V.val
  obtain ⟨c,hc⟩ := hu.exists_right_inv
  have hi : (algebraMap R E b)⁻¹ ∈ V := by
    have hi' : (algebraMap R E b)⁻¹ = c :=
      inv_eq_of_mul_eq_one_right (congrArg Subtype.val hc)
    rw [hi'];exact c.property
  refine h.atOrigin hv.ne_zero ⟨b,rfl⟩ ⟨a,he.symm⟩ ?_ ?_
  · intro g
    rw [translate_base,div_eq_mul_inv]
    exact V.mul_mem (hs.base _).choose hi
  · intro g
    rw [he,translate_base,div_eq_mul_inv]
    exact V.mul_mem (hs.base _).choose hi

variable [IsDomain R] [CharP R 2] [IsNoetherianRing T] [IsIntegrallyClosed T]
    [IsFractionRing T E]

theorem Motion.atBoundary (h : Motion X E γ) (hp : Divisor P) (hs : Stalk P V I)
    (hv : Invariant X (V : Set E)) (hi : Invariant X (idealSet I))
    (x : E) (hx : x ∈ V) : AtOrigin X γ V x := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective R x
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr (nonZeroDivisors.ne_zero hb)
  have hd (g : G.Point K) := fraction_order hp hs hv hi g _ hn
  refine h.atOrigin hn ⟨b,rfl⟩ ⟨a,(div_eq_iff hn).mp he⟩ hd (fun g => ?_)
  rw [map_mul,mul_div_assoc]
  exact V.mul_mem (hv.group g _ hx) (hd g)

theorem Motion.local_data (h : Motion X E γ) (hb : Boundary X T) (hp : Divisor P) :
    ∃ (V : Subalgebra K E) (I : Ideal V), Stalk P V I ∧ ∀ x ∈ T, AtOrigin X γ V x := by
  rcases hb P hp with ⟨V,I,hs,hv,hi⟩|⟨Q,V,I,hs,hq⟩
  · exact ⟨V,I,hs,fun x hx => h.atBoundary hp hs hv hi x (hs.base (⟨x,hx⟩ : T)).choose⟩
  exact ⟨V,I,hs,fun x hx => h.atOrbit hq x (hs.base (⟨x,hx⟩ : T)).choose⟩

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
