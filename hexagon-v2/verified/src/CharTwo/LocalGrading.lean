import CharTwo.LocalOrders

/-!
# Localizing a representative filtration

When the first positive filtration ideal is maximal, localization
there leaves every associated graded piece unchanged. This allows
the finite-jet computation to be done in the original polynomial ring.
-/

namespace CharTwo.Local
noncomputable section
open Symbol
variable {R : Type} [CommRing R] (W : ℕ → Ideal R) [Filtration W]
    (p : Ideal R) [p.IsPrime]

local notation "S" => Localization.AtPrime p
local notation "φ" => algebraMap R (S)

def loc (n : ℕ) : Ideal (S) := (W n).map (φ)

instance : Filtration (loc W p) where
  zero := by rw [loc, Filtration.zero (W := W), Ideal.map_top]
  down _ _ h := Ideal.map_mono (Filtration.down h)
  mul i j := by
    rw [loc, loc, ← Ideal.map_mul]
    exact Ideal.map_mono (Filtration.mul i j)

omit [Filtration W] in
theorem loc_mem (n : ℕ) (x : R) (h : x ∈ W n) : φ x ∈ loc W p n := Ideal.mem_map_of_mem _ h

def locGr : Gr W →+* Gr (loc W p) := mapGr (φ) (loc_mem W p)

theorem locGr_term {n : ℕ} {x : R} (hx : x ∈ W n) :
    locGr W p (term W n x hx) = term (loc W p) n (φ x) (loc_mem W p n x hx) :=
  mapGr_term _ _ hx

variable (hp : p = W 1) (hmax : p.IsMaximal)
include hp hmax

theorem locGr_injective : Function.Injective (locGr W p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨r, rfl⟩ := grMk_surjective W x
  change grMk (loc W p) (mapRees (φ) (loc_mem W p) r) = 0 at hx
  apply (grMk_eq_zero_iff W r).mpr
  intro n
  have he := (grMk_eq_zero_iff _ _).mp hx n
  change (r.val.map (φ)).coeff n ∈ (W (n+1)).map (φ) at he
  rw [Polynomial.coeff_map, IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl] at he
  obtain ⟨a, ha, he⟩ := he
  obtain ⟨b, i, hi, hb⟩ := hmax.exists_inv ha
  have h₁ := (W (n+1)).mul_mem_left b he
  have h₂ : i * r.val.coeff n ∈ W (n+1) := by
    rw [mul_comm]
    exact Symbol.mul_mem (coeff_mem W r n) (hp ▸ hi)
  have h := (W (n+1)).add_mem h₁ h₂
  rwa [← mul_assoc, ← add_mul, hb, one_mul] at h

theorem locGr_surjective : Function.Surjective (locGr W p) := by
  intro y
  change y ∈ (locGr W p).range
  induction y using gr_induction (loc W p) with
  | zero => exact Subring.zero_mem _
  | add _ _ h₁ h₂ => exact Subring.add_mem _ h₁ h₂
  | hom n z hz =>
    obtain ⟨⟨⟨x, hx⟩, ⟨a, ha⟩⟩, he⟩ :=
      (IsLocalization.mem_map_algebraMap_iff p.primeCompl (S)).mp hz
    change z * φ a = φ x at he
    obtain ⟨b, i, hi, hb⟩ := hmax.exists_inv ha
    refine ⟨term W n (b*x) ((W n).mul_mem_left b hx), ?_⟩
    rw [locGr_term, eq_comm, term_eq_iff]
    have heq : z - φ (b * x) = z * φ i := by
      rw [map_mul, ← he, mul_left_comm, ← map_mul, sub_eq_iff_eq_add,
        ← mul_add, ← map_add, add_comm i, hb, map_one, mul_one]
    rw [heq]
    exact Symbol.mul_mem hz (loc_mem W p 1 i (hp ▸ hi))

/-- The global and localized associated graded rings are canonically
isomorphic at a closed point. -/
def locGrEquiv (hp : p = W 1) (hmax : p.IsMaximal) : Gr W ≃+* Gr (loc W p) :=
  RingEquiv.ofBijective (locGr W p)
    ⟨locGr_injective W p hp hmax, locGr_surjective W p hp hmax⟩

end
end CharTwo.Local
