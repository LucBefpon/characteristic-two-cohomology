import CharTwo.LocalFiltration

/-!
# Finiteness of the cycle and cohomology Rees rings

Every square in the cochain Rees algebra has cycle coefficients in
the correct ideal powers. Quadratic integrality therefore gives
Noetherianity of the cycle subring. The cohomology Rees ring is its
quotient. This also supplies the dimension inequality for cochain
orders on cohomology.
-/

namespace CharTwo.Local
noncomputable section
open Symbol Polynomial

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K B]

theorem noetherian_of_squares [CharP K 2] [Algebra.FiniteType K B]
    (f : A →+* B) (hi : Function.Injective f)
    (hc : ∀ c : K, algebraMap K B c ∈ f.range) (hs : ∀ x : B, x ^ 2 ∈ f.range) :
    IsNoetherianRing A := by
  let S : Subalgebra K B := { __ := f.range, algebraMap_mem' := hc }
  let : Algebra.FiniteType K S := finiteType_of_pairs S id
    (fun x => by rw [id_eq, twice K]; exact S.zero_mem)
    (fun x => by rw [id_eq, ← pow_two]; exact hs x)
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  let e : A ≃+* S := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ he => hi (congrArg Subtype.val he), f.rangeRestrict_surjective⟩
  exact isNoetherianRing_of_ringEquiv S e.symm

variable {Q : Type} [CommRing Q] [Algebra K Q] (D : Differential K Q) (m : Ideal Q)

/-- Inclusion into the ordinary Rees algebra of the cochain ideal. -/
def reesIncl : rees (Z D m) →+* reesAlgebra m :=
  ((mapRingHom D.cycles.val.toRingHom).comp (rees (Z D m)).subtype).codRestrict _ fun r n => by
    change (r.val.map D.cycles.val.toRingHom).coeff n ∈ m ^ n
    rw [coeff_map]
    exact coeff_mem _ r n

theorem reesIncl_injective : Function.Injective (reesIncl D m) :=
  fun _ _ he => Subtype.ext
    (Polynomial.map_injective D.cycles.val.toRingHom Subtype.val_injective (congrArg Subtype.val he))

theorem reesIncl_mono (n : ℕ) (z : D.cycles) (hz : z ∈ Z D m n) :
    (reesIncl D m (mono (Z D m) n z hz)).val = monomial n z.val :=
  Polynomial.map_monomial D.cycles.val.toRingHom

theorem reesIncl_scalar (c : K) :
    algebraMap K (reesAlgebra m) c ∈ (reesIncl D m).range := by
  let z := algebraMap K D.cycles c
  refine ⟨mono (Z D m) 0 z (mem_zero _ _), ?_⟩
  apply Subtype.ext
  rw [reesIncl_mono, monomial_zero_left]
  rfl

variable [CharP K 2]

theorem reesIncl_square (r : reesAlgebra m) : r ^ 2 ∈ (reesIncl D m).range := by
  rcases subsingleton_or_nontrivial (reesAlgebra m) with h | h
  · exact ⟨0, Subsingleton.elim _ _⟩
  let : CharP (reesAlgebra m) 2 := charP_of_injective_ringHom
    (algebraMap K (reesAlgebra m)).injective 2
  rw [reesAlgebra.as_sum_support r, CharTwo.sum_sq]
  apply Subring.sum_mem
  intro n hn
  let a := r.val.coeff n
  let z : D.cycles := ⟨a ^ 2, D.sq_cycle a⟩
  have ha : a ∈ m ^ n := r.property n
  have hz : z ∈ Z D m (n+n) := by
    rw [mem_Z]
    change a ^ 2 ∈ m ^ (n+n)
    rw [pow_two]
    exact mul_pow_mem ha ha
  refine ⟨mono (Z D m) (n+n) z hz, ?_⟩
  apply Subtype.ext
  rw [reesIncl_mono]
  change monomial (n+n) (a ^ 2) = (monomial n a) ^ 2
  rw [pow_two, pow_two, monomial_mul_monomial]

variable [Algebra.FiniteType K Q]

theorem cycle_rees_noetherian : IsNoetherianRing (rees (Z D m)) := by
  let := Algebra.FiniteType.isNoetherianRing K Q
  let : Algebra.FiniteType K (reesAlgebra m) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K Q) inferInstance
  exact noetherian_of_squares (reesIncl D m) (reesIncl_injective D m)
    (reesIncl_scalar D m) (reesIncl_square D m)

theorem class_rees_noetherian : IsNoetherianRing (rees (L D m)) := by
  let := cycle_rees_noetherian D m
  exact isNoetherianRing_of_surjective _ _ _ (class_rees_surjective D m)

/-- One direction of the dimension comparison suffices for the local
bound and the equality criterion. -/
theorem dim_point_le_graded (p : Ideal D.H) [p.IsPrime] (hp : L D m 1 ≤ p) :
    ringKrullDim (Localization.AtPrime p) ≤ ringKrullDim (Gr (L D m)) := by
  let := class_rees_noetherian D m
  exact local_dim_le (L D m) ⟨p, inferInstance⟩ hp

end
end CharTwo.Local
