import PhaseTwo.ManuscriptEmbeddingChartDivisor

/-!
# Every rational function has translation ratios regular at an invariant divisor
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

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] [IsDomain R]

variable [CharP R 2] [IsNoetherianRing T] [IsIntegrallyClosed T] [IsFractionRing T E]

omit [IsNoetherianRing T] [IsIntegrallyClosed T] in
theorem field_stalk (hs : Stalk P V I) : IsFractionRing V E := by
  obtain ⟨_,_,_,_,_,rfl⟩ := hs
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl V E

theorem fraction_order (hp : Divisor P) (hs : Stalk P V I)
    (h : Invariant X (V : Set E)) (hi : Invariant X (idealSet I))
    (g : G.Point K) (z : E) (hz : z ≠ 0) : translate X E g z / z ∈ V := by
  let := field_stalk hs
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective V z
  have hn : (b : E) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective V E)).mpr
    (nonZeroDivisors.ne_zero hb)
  have hs' : (a : E) = z * b := (div_eq_iff hn).mp he
  obtain ⟨c,hc⟩ := local_order hp hs h hi g a
  obtain ⟨d,hd⟩ := local_order hp hs h hi g⁻¹ b
  have he' := congrArg (translate X E g) hd
  rw [translate_inverse,map_mul] at he'
  have htt : translate X E g z / z = c * translate X E g d := by
    apply (div_eq_iff hz).mpr
    apply mul_right_cancel₀ (show translate X E g b ≠ 0 from
      (map_ne_zero_iff _ (translate X E g).injective).mpr hn)
    rw [←map_mul,← hs',hc,hs']
    calc
      _ = (c * z) * (b : E) := by ring
      _ = _ := by
        conv_lhs => rw [he']
        ring
  rw [htt]
  exact V.mul_mem c.property (h.group _ _ d.property)

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
