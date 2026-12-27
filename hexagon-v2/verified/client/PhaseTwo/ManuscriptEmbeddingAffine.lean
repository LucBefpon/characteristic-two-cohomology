import PhaseTwo.ManuscriptEmbeddingCenter
import PhaseTwo.ManuscriptEmbeddingBorel
import PhaseTwo.ManuscriptEmbeddingPoles
import PhaseTwo.ManuscriptEmbeddingStalk

/-!
# Preservation of ideals on every invariant affine orbit cover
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

variable [IsDomain R] {P : Ideal R} {v z : R}
    [Algebra R E] {D : E →+ E} {T : Subalgebra K E} {I : Ideal T}

omit [Algebra K R] [IsDomain R] in
theorem Extension.localize (h : Extension C D) (s : Stalk P T I)
    (x : E) (hx : x ∈ T) : D x ∈ T := by
  obtain ⟨b,a,hb,he⟩ := s.present hx
  have he' : x * algebraMap R E (b^2) = algebraMap R E (b*a) := by
    rw [map_mul,←he,mul_left_comm,map_pow,sq]
  exact (s.satisfies hb ((mul_comm ..).trans (h.clear he'))).choose

omit [Algebra K R] [IsDomain R] in
theorem Extension.localIdeal (h : Extension C D) (s : Stalk P T I)
    (hp : ∀ a ∈ P, C a ∈ P) {x : E} (hx : x ∈ idealSet I) : D x ∈ idealSet I := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨b,a,hb,he⟩ := s.present hx
  obtain ⟨_,ha⟩ := s.satisfies hb he
  have he' : x * algebraMap R E (b^2) = algebraMap R E (b*a) := by
    rw [map_mul,←he,mul_left_comm,map_pow,sq]
  obtain ⟨h₀,h₁⟩ := s.satisfies hb ((mul_comm ..).trans (h.clear he'))
  exact ⟨h₀,h₁.mpr (hp _ (P.mul_mem_left b (ha.mp hx')))⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Frame.bprime [IsNoetherianRing R] [IsIntegrallyClosed R] (f : Frame p X j C v z)
    (red : G.Reductive) (hp : Divisor P) (h : BStable F X P) :
    ∀ x ∈ P, sectionMap C z x ∈ P := by
  intro x hx
  by_cases hv : v ∈ P
  · have hz : z ∈ P := hp.1.mem_of_pow_mem 2 (by rw [f.square];exact P.mul_mem_right _ hv)
    exact hp.product f.dual.linear hz hx
  exact f.borel_prime red h hp.1 hv hx

variable [CharP R 2] [IsScalarTower K R E] [IsFractionRing R E]

/-- One operator on the rational function field, quantified simultaneously
over all generic invariant centers and all B-stable divisors on the cover. -/
structure Compatible (F : G.Flag) (X : G.AlgebraAction R) (C : R →+ R)
    (D : E →+ E) : Prop where
  extendsMap : Extension C D
  group : ∀ (T : Subalgebra K E) (I : Ideal T), Center X T I →
    ∀ x ∈ idealSet I, D x ∈ idealSet I
  borel : ∀ P : Ideal R, Divisor P → BStable F X P → ∀ x ∈ P, C x ∈ P

theorem Frame.compatible [IsNoetherianRing R] [IsIntegrallyClosed R] (f : Frame p X j C v z)
    (red : G.Reductive) :
    ∃ D : E →+ E, Compatible F X (sectionMap C z) D := by
  obtain ⟨D,h⟩ := extend (E := E) f.dual.linear
  exact ⟨_,h.sectionMap z,fun _ _ c _ hx => f.center red h c hx,fun _ => f.bprime red⟩

end
end PhaseTwo.ManuscriptEmbedding
