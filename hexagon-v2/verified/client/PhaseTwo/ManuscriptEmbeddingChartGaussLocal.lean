import PhaseTwo.ManuscriptEmbeddingPoles
import Mathlib.RingTheory.Polynomial.Content

/-!
# A coefficient form of Gauss's lemma on normal affine charts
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

open Polynomial

theorem gauss_dvd [IsDomain S] [NormalizedGCDMonoid S] {a : S} {f g : Polynomial S}
    (h : ∀ i, a ∣ (f*g).coeff i) (i j : ℕ) : a ∣ f.coeff i * g.coeff j := by
  have hm := (dvd_content_iff_C_dvd.mpr ((C_dvd_iff_dvd_coeff ..).mpr h))
  rw [(associated_content_mul ..).dvd_iff_dvd_right] at hm
  exact hm.trans (mul_dvd_mul (content_dvd_coeff i) (content_dvd_coeff j))

theorem local_dvd [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    {P : Ideal R} (hp : Divisor P) {a : R} {f g : Polynomial R}
    (h : ∀ i, a ∣ (f*g).coeff i) (i j : ℕ) :
    ∃ b : R, b ∉ P ∧ a ∣ b * (f.coeff i * g.coeff j) := by
  let := hp.1
  let V := Localization.AtPrime P
  let hn : IsNoetherianRing V := IsLocalization.isNoetherianRing P.primeCompl V inferInstance
  have hnf := IsLocalization.AtPrime.not_isField R hp.2.1 V
  let : IsDiscreteValuationRing V := ((IsDiscreteValuationRing.TFAE V hnf).out 5 1).mp hp.principal
  let : NormalizedGCDMonoid V := Classical.arbitrary _
  let u := algebraMap R V
  have hf (n : ℕ) : u a ∣ (f.map u * g.map u).coeff n := by
    rw [← Polynomial.map_mul,coeff_map]
    exact map_dvd u (h n)
  obtain ⟨x,hx⟩ := gauss_dvd hf i j
  obtain ⟨⟨z,b⟩,he⟩ := IsLocalization.surj P.primeCompl x
  refine ⟨b,b.property,z,?_⟩
  apply IsLocalization.injective V P.primeCompl_le_nonZeroDivisors
  rw [coeff_map,coeff_map] at hx
  change u _ = u _
  rw [map_mul,map_mul,hx,map_mul,mul_comm (u (b : R)),mul_assoc,he]

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
