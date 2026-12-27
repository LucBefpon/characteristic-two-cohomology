import EveCartierCompare
import PhaseTwo.ManuscriptEmbeddingComponents

/-!
# The divisor condition retained by OnCharts

Write the chosen operator as C(a · -) using the actual invariant trace
C. Every minimal prime of the highest function v contains z, hence also
a = C(a · az) by compatibility. The equation z² = v · nv and C(z) = 1
then improve membership in the radical to the divisibility v ∣ a².
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Vertex.FRegular PhaseTwo.ManuscriptEmbedding PhaseTwo.Trace
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000

variable {R : Type} [CommRing R] {C S : R →+ R} {a z v : R}

/-- A normalized trace bounds the multiplicities of every factor of z².
This elementary descent works without factoriality. -/
theorem square_in_principal (h : FLinear 1 C) (hz : C z = 1) (hv : v ∣ z^2)
    (ha : a ∈ (Ideal.span {v}).radical) : v ∣ a^2 := by
  have cut {x y : R} (hx : v ∣ x) (hy : v ∣ y) : v ∣ C (x*y) := by
    obtain ⟨r,rfl⟩ := hx
    obtain ⟨s,rfl⟩ := hy
    rw [mul_mul_mul_comm,←sq,h.square]
    exact dvd_mul_right _ _
  have step (n : ℕ) (hu : v ∣ z*a^(n+1)) (hw : v ∣ a^(n+2)) : v ∣ a^2 := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      have hs : v ∣ z*a^(n+1) := by
        have hd : v ∣ z*a^((n+1)*2) :=
          hu.trans (mul_dvd_mul_left z (pow_dvd_pow a (by omega)))
        have hc := cut hv hd
        rw [show z^2*(z*a^((n+1)*2)) = (z*a^(n+1))^2*z by ring,h.square,hz,mul_one] at hc
        exact hc
      apply ih hs
      have hc := cut hs hw
      rw [show z*a^(n+1)*a^(n+1+2) = (a^(n+2))^2*z by ring,h.square,hz,mul_one] at hc
      exact hc
  obtain ⟨n,hn⟩ := ha
  have h₀ := Ideal.mem_span_singleton.mp hn
  exact step n (dvd_mul_of_dvd_right (h₀.trans (pow_dvd_pow a (by omega))) _)
    (h₀.trans (pow_dvd_pow a (by omega)))

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [Algebra K R]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {j : R →ₐ[K] A}

omit [Algebra.FiniteType K A] in
theorem frame_principal (f : Frame p X j C v z) : BStable F X (Ideal.span {v}) := by
  constructor
  · intro t x hx
    have he : X.act (F.T.τ t) v = (character d.rootSum t : K) • v := by
      apply f.chart.inj
      rw [f.chart.act,f.weight,map_smul]
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [Ideal.mem_span_singleton,map_mul,he,Algebra.smul_def]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  intro g hg x hx
  have he : X.act g v = v := f.chart.inj ((f.chart.act _ _).trans (f.high g hg))
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [Ideal.mem_span_singleton,map_mul,he]
  exact dvd_mul_right _ _

variable [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

/-- This is the extra use of the full chart theorem beyond B-canonicity. -/
theorem divisor_bound (red : G.Reductive) (f : Frame p X j C v z)
    (hB : ∀ P : Ideal R, Divisor P → BStable F X P → ∀ x ∈ P, S x ∈ P)
    (ha : ∀ x, S x = C (a*x)) : v ∣ a^2 := by
  apply square_in_principal f.dual.linear f.unit (show v ∣ z^2 from ⟨_,f.square⟩)
  rw [← Ideal.sInf_minimalPrimes,Ideal.mem_sInf]
  intro P hp
  have hv : v ∈ P := hp.1.2 (Ideal.subset_span rfl)
  have hz : z ∈ P := hp.1.1.mem_of_pow_mem 2 (by rw [f.square]; exact P.mul_mem_right _ hv)
  have h := hB P (principal_divisor f.nonzero hp)
    ((frame_principal f).component red d hp) (a*z) (P.mul_mem_left _ hz)
  rw [ha,← mul_assoc,← sq,f.dual.linear.square,f.unit,mul_one] at h
  exact h

#print axioms square_in_principal
#print axioms frame_principal
#print axioms divisor_bound
end EveCartier
end
