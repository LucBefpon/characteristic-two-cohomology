import PhaseTwo.ManuscriptEmbeddingIterate

/-!
# Uniform pole removal along the boundary of a chart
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

variable [IsDomain R] [CharP R 2] [Algebra R E] [IsFractionRing R E] [IsScalarTower K R E]
    {T : Subalgebra K E} [IsNoetherianRing T] [IsFractionRing T E] [IsIntegrallyClosed T]
    {D : E →+ E}

theorem Compatible.boundary (h : Compatible F X C D) (hb : Boundary X T) (x : E)
    (hx : ∀ P : Ideal T, Divisor P → denominators T x ≤ P → InvariantPoint X P) :
    ∃ n : ℕ, ∀ e ≥ n, ∀ a ∈ T, iter D e (a*x) ∈ T := by
  apply remove_poles h.extendsMap.linear
  rintro y ⟨hy,hI⟩
  refine ⟨h.chart hb hy,?_⟩
  rw [←Ideal.sInf_minimalPrimes,Ideal.mem_sInf] at hI ⊢
  intro P hp
  exact h.stable (hx P (denom_minimal hp) hp.1.2) (hI hp) _

variable {d' : ℕ} {U : E →+ E} {V : R →+ R}

omit [Algebra K R] [IsDomain R] [CharP R 2] [IsFractionRing R E] [IsScalarTower K R E]
    [IsNoetherianRing T] [IsFractionRing T E] [IsIntegrallyClosed T] in
theorem regular_on_stalk {P : Ideal R} {I : Ideal T} (hs : Stalk P T I)
    (hu : FLinear d' U) (hv : ∀ a, U (algebraMap R E a) = algebraMap R E (V a))
    (x : E) (hx : x ∈ T) : U x ∈ T := by
  obtain ⟨b,a,hb,he⟩ := hs.present hx
  have ht : U x * algebraMap R E b = algebraMap R E (V (b^(2^d'-1)*a)) := by
    rw [mul_comm,←hu,←hv,map_mul (algebraMap R E),map_pow (algebraMap R E),←he,mul_comm x,←mul_assoc,←pow_succ,
      Nat.sub_add_cancel (show 1 ≤ 2^d' from pow_pos (by decide : 0 < (2:ℕ)) d')]
  exact (hs.satisfies hb ht).choose

theorem Compatible.value (h : Compatible F X C D) (hb : Boundary X T)
    (hu : FLinear d' U) (hv : ∀ a, U (algebraMap R E a) = algebraMap R E (V a))
    (b : R) (z : T) :
    ∃ n : ℕ, ∀ e ≥ n, ∀ a ∈ T, iter D e (a * U (algebraMap R E b*z)) ∈ T := by
  apply h.boundary hb
  intro P hp hle
  rcases hb P hp with hi|⟨_,L,I,hl,hr⟩
  · exact hi
  have hm : algebraMap R E b * (z : E) ∈ L :=
    L.mul_mem (hr.base b).choose (hl.base z).choose
  obtain ⟨u,v,hu',he⟩ := hl.present (regular_on_stalk hr hu hv _ hm)
  exact (hu' (hle (show u ∈ denominators T (U (algebraMap R E b*z)) by
    change algebraMap T E u * _ ∈ T
    rw [mul_comm,he]
    exact v.property))).elim

end
end PhaseTwo.ManuscriptEmbedding
