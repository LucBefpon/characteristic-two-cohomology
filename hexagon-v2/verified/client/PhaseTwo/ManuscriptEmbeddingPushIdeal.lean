import PhaseTwo.ManuscriptEmbeddingComponents
import PhaseTwo.ManuscriptEmbeddingQuotient

/-!
# Radical principal ideals and the components of their restrictions
-/
namespace PhaseTwo.ManuscriptEmbedding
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

variable {q : R →ₐ[K] S} {a : R} {V : S →+ S} {Q : Ideal S}

theorem split_radical (h : FLinear 1 V) (h1 : V 1 = 1)
    (hi : ∀ y ∈ Q, V y ∈ Q) : Q.IsRadical := by
  apply (Ideal.isRadical_iff_pow_one_lt 2 one_lt_two).mpr
  intro y hy
  have hh := hi _ (show y^2*1 ∈ Q by rwa [mul_one])
  rw [h.square,h1,mul_one] at hh
  exact hh

theorem split_image [IsNoetherianRing S] (hq : Function.Surjective q)
    (hv : ∀ x, V (q x) = q (C x)) (h : FLinear 1 V) (h1 : V 1 = 1)
    (ha : ∀ x ∈ (Ideal.span {a}).radical, C x ∈ (Ideal.span {a}).radical)
    (hp : Divisor Q) (hn : q a ≠ 0) (hm : q a ∈ Q) : ∀ y ∈ Q, V y ∈ Q := by
  let I := (Ideal.span {a}).radical
  let J := I.map q
  have he : ∀ y ∈ J, V y ∈ J := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hy
    rw [hv]
    exact Ideal.mem_map_of_mem q (ha _ hx)
  have hs : J ≤ Q := by
    apply Ideal.map_le_iff_le_comap.mpr
    exact (hp.1.comap q).radical_le_iff.mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr (show a ∈ Ideal.comap q Q from hm))
  have hx : q a ∈ J := Ideal.mem_map_of_mem q (Ideal.le_radical (Ideal.subset_span rfl))
  refine compatible_component h (split_radical h h1 he) he ⟨⟨hp.1,hs⟩,?_⟩
  intro P hP hle
  exact hp.2.2 P hP.1 (fun h₀ => hn (P.eq_bot_iff.mp h₀ _ (hP.2 hx))) hle

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]

theorem stable_radical (red : G.Reductive) (d : F.Data)
    (hb : ∀ P : Ideal R, Divisor P → BStable F X P → ∀ x ∈ P, C x ∈ P)
    (hs : BStable F X (Ideal.span {a})) (hn : a ≠ 0) :
    ∀ x ∈ (Ideal.span {a}).radical, C x ∈ (Ideal.span {a}).radical := by
  rw [←Ideal.sInf_minimalPrimes]
  intro x hx
  rw [Ideal.mem_sInf] at hx ⊢
  exact fun P hp => hb P (principal_divisor hn hp) (hs.component red d hp) _ (hx hp)

end
end PhaseTwo.ManuscriptEmbedding
