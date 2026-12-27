import PhaseTwo.ManuscriptEmbeddingChartMotion
import PhaseTwo.ManuscriptEmbeddingModelHeight

/-!
# Translation and the order at an invariant prime divisor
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

theorem divisor_powers [IsNoetherianRing T] [IsIntegrallyClosed T]
    (hp : Divisor P) (hs : Stalk P V I) (J : Ideal V) (hJ : J ≠ ⊥) :
    ∃ n : ℕ, J = I^n := by
  have hd := (Model.compare hs).mp hp
  obtain ⟨_,_,_,_,_,rfl⟩ := hs
  let := IsLocalization.isNoetherianRing P.primeCompl V inferInstance
  have hn := isIntegrallyClosed_of_isLocalization V _ P.primeCompl_le_nonZeroDivisors
  have hf := IsLocalization.AtPrime.not_isField T hp.2.1 V
  have h : IsIntegrallyClosed V ∧ ∃! Q : Ideal V, Q ≠ ⊥ ∧ Q.IsPrime := by
    refine ⟨hn,_,⟨hd.2.1,hd.1⟩,?_⟩
    rintro Q ⟨hQ,hq⟩
    have hle := IsLocalRing.le_maximalIdeal hq.ne_top
    exact le_antisymm hle (hd.2.2 _ hq hQ hle)
  have hp' : ∀ Q : Ideal V, Q ≠ ⊥ → ∃ n : ℕ, Q = IsLocalRing.maximalIdeal V ^ n :=
    ((IsDiscreteValuationRing.TFAE V hf).out 4 7).mp h
  exact hp' J hJ

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] [IsDomain R]

variable [CharP R 2]

theorem local_order [IsNoetherianRing T] [IsIntegrallyClosed T]
    (hp : Divisor P) (hs : Stalk P V I)
    (h : Invariant X (V : Set E)) (hi : Invariant X (idealSet I))
    (g : G.Point K) (a : V) : ∃ c : V, translate X E g a = (a : E) * c := by
  let φ := ((translate X E g).comp V.val).codRestrict V
    (fun x => h.group g _ x.property)
  have hh : I.map φ ≤ I := Ideal.map_le_iff_le_comap.mpr fun x hx => by
    obtain ⟨_,ht⟩ := hi.group g x ⟨x.property,hx⟩
    exact ht
  by_cases ha : a = 0
  · exact ⟨0,by rw [ha,Subalgebra.coe_zero,map_zero,zero_mul]⟩
  have hn : Ideal.span {a} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  obtain ⟨n,he⟩ := divisor_powers hp hs _ hn
  have hm : (Ideal.span {a}).map φ ≤ Ideal.span {a} := by
    rw [he,Ideal.map_pow]
    exact pow_le_pow_left' hh _
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp
    (hm (Ideal.mem_map_of_mem φ (Ideal.subset_span (Set.mem_singleton a))))
  exact ⟨c,congrArg Subtype.val hc⟩

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
