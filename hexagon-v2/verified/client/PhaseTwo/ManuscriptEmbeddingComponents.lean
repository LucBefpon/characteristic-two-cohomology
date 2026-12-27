import PhaseTwo.ManuscriptEmbeddingMinimal
import PhaseTwo.ManuscriptEmbeddingBorel

/-!
# Minimal components under a connected group and under Frobenius splitting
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

variable [IsNoetherianRing R] {P I : Ideal R}

theorem compatible_component (hc : FLinear 1 C) (hi : I.IsRadical)
    (h : ∀ x ∈ I, C x ∈ I) (hp : P ∈ I.minimalPrimes) :
    ∀ x ∈ P, C x ∈ P := by
  obtain ⟨a,ha,he⟩ := separate hp
  intro x hx
  have hm : a^2*x ∈ I := by
    rw [sq,mul_assoc,mul_comm a x]
    exact I.mul_mem_left _ (hi (he x hx))
  have hn := hp.1.2 (h _ hm)
  rw [hc.square] at hn
  exact (hp.1.1.mem_or_mem hn).resolve_left ha

variable [Algebra.FiniteType K A]

theorem component (H : Subgroup (G.Point K)) (hc : G.Connected (H : Set (G.Point K)))
    (hs : ∀ g ∈ H, ∀ x ∈ I, X.act g x ∈ I) (hp : P ∈ I.minimalPrimes) :
    ∀ g ∈ H, ∀ x ∈ P, X.act g x ∈ P := by
  let := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨b,hb,h⟩ := separate hp
  let M := P.restrictScalars K
  have hn : M.mkQ b ≠ 0 := fun h₀ => hb ((Submodule.Quotient.mk_eq_zero M).mp h₀)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hn
  let u := l.comp M.mkQ
  have ev (f : R →ₗ[K] K) (x : R) (g : G.Point K) :
      g.eval (X.rep.coeff f x) = f (X.act g x) :=
    (X.rep.coeff_eval f (G.pointDual g) x).trans (congrArg f (X.act_rep g x))
  have hi : X.rep.coeff u b ∉ vanishIdeal (H : Set (G.Point K)) := by
    intro hm
    have hh := hm 1 H.one_mem
    rw [ev,X.act_one,AlgHom.id_apply] at hh
    exact one_ne_zero (hl.symm.trans hh)
  intro g hg x hx
  change X.act g x ∈ M
  apply (Submodule.Quotient.mk_eq_zero M).mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro k
  let v := k.comp M.mkQ
  have hm : X.rep.coeff v x * X.rep.coeff u b ∈ vanishIdeal (H : Set (G.Point K)) := by
    intro t ht
    rw [map_mul,ev,ev]
    obtain ⟨n,hn⟩ := h x hx
    have hh := hp.1.2 (hs t ht _ hn)
    rw [map_pow,map_mul] at hh
    rcases hp.1.1.mem_or_mem (hp.1.1.mem_of_pow_mem n hh) with h₁|h₂
    · have he : v (X.act t x) = 0 := (congrArg k ((Submodule.Quotient.mk_eq_zero M).mpr h₁)).trans
        (map_zero k)
      rw [he,zero_mul]
    have he : u (X.act t b) = 0 := (congrArg l ((Submodule.Quotient.mk_eq_zero M).mpr h₂)).trans
      (map_zero l)
    rw [he,mul_zero]
  exact (ev v x g).symm.trans (((hc.prime.mem_or_mem hm).resolve_right hi) g hg)

theorem BStable.component [CharP K 2] [IsAlgClosed K] (red : G.Reductive) (d : F.Data)
    (h : BStable F X I) (hp : P ∈ I.minimalPrimes) : BStable F X P := by
  have ht : ∀ g ∈ F.T.τ.range, ∀ x ∈ I, X.act g x ∈ I := by
    rintro _ ⟨t,rfl⟩
    exact h.torus t
  have hu := h.upper
  rw [(d.radicals red).1] at hu
  refine ⟨fun t => ManuscriptEmbedding.component _ F.T.connected_points ht hp _ ⟨t,rfl⟩,?_⟩
  rw [(d.radicals red).1]
  exact ManuscriptEmbedding.component _ (F.T.rising_connected d.twiceRho) hu hp

end
end PhaseTwo.ManuscriptEmbedding
