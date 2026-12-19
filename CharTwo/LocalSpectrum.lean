import CharTwo.LocalAffineDimension
import Frontier.LiftDimension

/-!
# Maps containing squares and closed points on an affine component

The induced map of spectra identifies the source with the closed
subset cut out by the kernel. We record the order and topological
consequences when the kernel is nil, and lift full-dimensional
chains through any given closed point on an affine component.
-/

namespace CharTwo.Local
noncomputable section
open Frontier.Lift
set_option autoImplicit false
variable {R A K : Type} [CommRing R] [CommRing A]

def Squares (f : R →+* A) := ∀ x, ∃ r, f r = x^2

namespace Squares
variable {f : R →+* A} (h : Squares f)
include h

theorem integral : f.IsIntegral := by
  let := f.toAlgebra
  intro x
  obtain ⟨r,hr⟩ := h x
  apply IsIntegral.of_pow (show 0 < 2 by decide)
  rw [← hr]
  exact isIntegral_algebraMap (R := R) (x := r)

theorem powers : ∀ x, ∃ (r : R) (n : ℕ), 0 < n ∧ f r = x^n := by
  intro x
  obtain ⟨r,hr⟩ := h x
  exact ⟨r,2,by decide,hr⟩

theorem strict : StrictMono (PrimeSpectrum.comap f) := strict_pull f h.powers

theorem reflects {P Q : PrimeSpectrum A} (hle : PrimeSpectrum.comap f P ≤ PrimeSpectrum.comap f Q) :
    P ≤ Q := reflect_le f h.powers hle

theorem above (M : Ideal R) [M.IsPrime] (hm : RingHom.ker f ≤ M) :
    ∃ Q : Ideal A, Q.IsPrime ∧ Ideal.comap f Q = M := by
  let := f.toAlgebra
  let : Algebra.IsIntegral R A := ⟨h.integral⟩
  rw [RingHom.ker_eq_comap_bot] at hm
  obtain ⟨Q,_,hQ,hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral M (⊥ : Ideal A) hm
  exact ⟨Q,hQ,hq⟩

theorem maximal_above (M : Ideal R) [hM : M.IsMaximal] (hm : RingHom.ker f ≤ M) :
    ∃ Q : Ideal A, Q.IsMaximal ∧ Ideal.comap f Q = M := by
  let := f.toAlgebra
  let : Algebra.IsIntegral R A := ⟨h.integral⟩
  obtain ⟨Q,hQ,hq⟩ := h.above M hm
  exact ⟨Q,Ideal.IsIntegral.isMaximal_of_isMaximal_under (R := R) Q (show (Ideal.comap f Q).IsMaximal by rw [hq]; exact hM),hq⟩

theorem bijective (hk : RingHom.ker f ≤ nilradical R) :
    Function.Bijective (PrimeSpectrum.comap f) := by
  constructor
  · intro P Q he
    exact (h.reflects he.le).antisymm (h.reflects he.ge)
  · intro M
    obtain ⟨Q,hQ,hq⟩ := h.above M.asIdeal (hk.trans (nilradical_le_prime _))
    exact ⟨⟨Q,hQ⟩, PrimeSpectrum.ext hq⟩

def orderIso (hk : RingHom.ker f ≤ nilradical R) : PrimeSpectrum A ≃o PrimeSpectrum R where
  toEquiv := Equiv.ofBijective (PrimeSpectrum.comap f) (h.bijective hk)
  map_rel_iff' := ⟨h.reflects, fun a => Ideal.comap_mono a⟩

theorem homeomorphism (hk : RingHom.ker f ≤ nilradical R) :
    IsHomeomorph (PrimeSpectrum.comap f) := by
  refine ⟨PrimeSpectrum.continuous_comap _, ?_, h.bijective hk⟩
  intro s hs
  rw [← isClosed_compl_iff, ← Set.image_compl_eq (h.bijective hk)]
  exact PrimeSpectrum.isClosedMap_comap_of_isIntegral _ h.integral _ hs.isClosed_compl

theorem dim (hk : RingHom.ker f ≤ nilradical R) :
    ringKrullDim R = ringKrullDim A := (Order.krullDim_eq_of_orderIso (h.orderIso hk)).symm

theorem dim_le : ringKrullDim A ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono _ h.strict

variable [IsDomain A]

theorem component_chain (K : Type) [Field K] [IsAlgClosed K] [Algebra K A] [Algebra.FiniteType K A]
    (M : Ideal R) [M.IsMaximal] (hm : RingHom.ker f ≤ M)
    {n : ℕ} (hn : ↑n ≤ ringKrullDim A) :
    ∃ p : LTSeries (PrimeSpectrum R), p.length = n ∧ p.last.asIdeal ≤ M ∧
      RingHom.ker f ≤ p.head.asIdeal := by
  obtain ⟨Q,hQ,hq⟩ := h.maximal_above M hm
  rw [← closed_point_dim K Q] at hn
  obtain ⟨p,hp,hle⟩ := (le_at_dim_iff Q).mp hn
  refine ⟨p.map _ h.strict, hp, ?_, ?_⟩
  · rw [LTSeries.last_map, PrimeSpectrum.comap_asIdeal, ← hq]
    exact Ideal.comap_mono hle
  · rw [LTSeries.head_map, PrimeSpectrum.comap_asIdeal, RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le

theorem through (K : Type) [Field K] [IsAlgClosed K] [Algebra K A] [Algebra.FiniteType K A]
    (M : Ideal R) [M.IsMaximal] (hm : RingHom.ker f ≤ M) :
    ringKrullDim A ≤ ringKrullDim (Localization.AtPrime M) := by
  obtain ⟨n,hn⟩ := affine_dim K A
  obtain ⟨p,hp,hle,_⟩ := h.component_chain K M hm hn.ge
  rw [hn]
  exact (le_at_dim_iff M).mpr ⟨p,hp,hle⟩

end Squares
end
end CharTwo.Local
