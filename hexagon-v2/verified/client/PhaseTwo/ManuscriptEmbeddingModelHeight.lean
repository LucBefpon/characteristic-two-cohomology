import PhaseTwo.ManuscriptEmbeddingCharts

/-!
# Codimension one is intrinsic to the common local ring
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

variable [IsDomain R] [Algebra R E] {Q : Ideal R} {L : Subalgebra K E} {I : Ideal L}

omit [Algebra K R] in
theorem compare (hs : Stalk Q L I) : Divisor Q ↔ Divisor I := by
  obtain ⟨hq,al,st,loc,l,rfl⟩ := hs
  let M := IsLocalRing.maximalIdeal L
  let e := IsLocalization.AtPrime.orderIsoOfPrime L Q
  have em : M.under R = Q := IsLocalization.AtPrime.under_maximalIdeal L Q
  have hm : M.IsPrime := inferInstance
  constructor
  · intro h
    have hn : M ≠ ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.not.mp
      (IsLocalization.AtPrime.not_isField R h.2.1 L)
    refine ⟨hm,hn,fun U hu h₀ _ => ?_⟩
    have h₁ : U.under R ≠ ⊥ :=
      (IsLocalization.bot_lt_under_prime Q.primeCompl L Q.primeCompl_le_nonZeroDivisors U h₀).ne'
    have h₂ : U.under R ≤ Q := (e ⟨U,hu⟩).property.2
    have h₃ : M.under R ≤ U.under R := em.le.trans (h.2.2 _ (hu.comap _) h₁ h₂)
    exact (e.le_iff_le (x := ⟨M,hm⟩) (y := ⟨U,hu⟩)).mp h₃
  intro h
  have hn : M.under R ≠ ⊥ :=
    (IsLocalization.bot_lt_under_prime Q.primeCompl L Q.primeCompl_le_nonZeroDivisors M h.2.1).ne'
  refine ⟨hq,em ▸ hn,fun J hj h₀ hle => ?_⟩
  obtain ⟨⟨U,hu⟩,he⟩ := e.surjective ⟨J,hj,hle⟩
  have he' : U.under R = J := congrArg Subtype.val he
  have hu' : U ≠ ⊥ := by
    obtain ⟨a,ha,ha'⟩ := J.ne_bot_iff.mp h₀
    have hr : algebraMap R L a ∈ U := (show a ∈ U.under R from he'.symm ▸ ha)
    intro hz
    rw [hz,Ideal.mem_bot] at hr
    exact ha' ((map_eq_zero_iff _ (IsLocalization.injective L Q.primeCompl_le_nonZeroDivisors)).mp hr)
  have hu'' := h.2.2 U hu hu' (IsLocalRing.le_maximalIdeal hu.ne_top)
  rw [←em,←he']
  exact Ideal.comap_mono hu''

end
end PhaseTwo.ManuscriptEmbedding.Model
