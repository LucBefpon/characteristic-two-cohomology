import CharTwo.LocalFractions
import CharTwo.LocalGrading

/-!
# Localizing cochains computes the filtered local cohomology algebra

An equality of primes on cycles gives the comparison, and clearing
cycle denominators proves exact agreement of the two filtrations.
-/

namespace CharTwo.Local.Fractions
noncomputable section

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [IsDomain A] (D : Differential K A) (m : Ideal A) [m.IsPrime] (S : Type)
    [CommRing S] [Algebra A S] [IsLocalization m.primeCompl S]
    [Algebra K S] [IsScalarTower K A S] (p : Ideal D.H) [p.IsPrime]
    (h : ∀ z : D.cycles, D.cls z ∈ p ↔ z.val ∈ m)

local notation "φ" => algebraMap A S
local notation "E" => localized D m S

include h

theorem push_units (s : p.primeCompl) : IsUnit (push D m S s.val) := by
  obtain ⟨z, hz⟩ := D.cls_surjective s.val
  have he : D.cls z ∉ p := hz.symm ▸ (show s.val ∉ p from s.property)
  rw [← hz]
  exact push_unit D m S z ((h z).not.mp he)

variable (T : Type) [CommRing T] [Algebra D.H T] [IsLocalization p.primeCompl T]
    [Algebra K T] [IsScalarTower K D.H T]
local notation "ι" => algebraMap D.H T

def cohom : T →ₐ[K] (E).H :=
  IsLocalization.liftAlgHom (M := p.primeCompl) (f := push D m S) (push_units D m S p h)

theorem cohom_eq (a : D.H) : cohom D m S p h T (ι a) = push D m S a := by
  rw [cohom, IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq (M := p.primeCompl) (S := T) _ _

theorem cohom_injective : Function.Injective (cohom D m S p h T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨⟨a, s⟩, he⟩ := IsLocalization.surj p.primeCompl x
  change x * ι s.val = ι a at he
  obtain ⟨z, rfl⟩ := D.cls_surjective a
  have he' : push D m S (D.cls z) = 0 := by
    rw [← cohom_eq D m S p h T, ← he, map_mul, hx, zero_mul]
  obtain ⟨t, ht, ht'⟩ := clear_boundary D m S z he'
  have ht'' : D.cls t ∈ p.primeCompl := (h t).not.mpr ht
  apply (IsLocalization.map_units T s).mul_right_cancel
  rw [he, zero_mul]
  apply (IsLocalization.map_units T (⟨D.cls t, ht''⟩ : p.primeCompl)).mul_right_cancel
  change ι (D.cls z) * ι (D.cls t) = 0 * ι (D.cls t)
  rw [← map_mul, ht', map_zero, zero_mul]

theorem cohom_lift {n : ℕ} {x : (E).H} (hx : x ∈ L (E) (m.map (φ)) n) :
    ∃ y : T, y ∈ (L D m n).map (ι) ∧ cohom D m S p h T y = x := by
  obtain ⟨a, s, hs, ha, he⟩ := clear_class D m S hx
  let t : p.primeCompl := ⟨D.cls s, (h s).not.mpr hs⟩
  let y := IsLocalization.mk' T (D.cls a) t
  have hy : y * ι (D.cls s) = ι (D.cls a) := IsLocalization.mk'_spec T _ t
  refine ⟨y, ?_, ?_⟩
  · exact (IsLocalization.mem_map_algebraMap_iff p.primeCompl T).mpr
      ⟨⟨⟨D.cls a, (mem_L D m).mpr ⟨a, ha, rfl⟩⟩, t⟩, hy⟩
  · apply (push_unit D m S s hs).mul_right_cancel
    rw [he, ← cohom_eq D m S p h T, ← cohom_eq D m S p h T, ← map_mul, hy]

theorem cohom_surjective : Function.Surjective (cohom D m S p h T) := by
  intro x
  have hx : x ∈ L (E) (m.map (φ)) 0 := Symbol.mem_zero _ _
  obtain ⟨y, _, hy⟩ := cohom_lift D m S p h T hx
  exact ⟨y, hy⟩

def cohomEquiv : T ≃ₐ[K] (E).H :=
  AlgEquiv.ofBijective (cohom D m S p h T)
    ⟨cohom_injective D m S p h T, cohom_surjective D m S p h T⟩

theorem cohom_order (n : ℕ) (x : T) :
    x ∈ (L D m n).map (ι) ↔ cohomEquiv D m S p h T x ∈ L (E) (m.map (φ)) n := by
  change _ ↔ cohom D m S p h T x ∈ _
  constructor
  · intro hx
    obtain ⟨⟨⟨a, ha⟩, s⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl T).mp hx
    change x * ι s.val = ι a at he
    have hi := congrArg (cohom D m S p h T) he
    rw [map_mul, cohom_eq, cohom_eq] at hi
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (push_units D m S p h s)
    have hm := (L (E) (m.map (φ)) n).mul_mem_right b (push_order D m S ha)
    rwa [← hi, mul_assoc, hb, mul_one] at hm
  · intro hx
    obtain ⟨y, hy, he⟩ := cohom_lift D m S p h T hx
    exact cohom_injective D m S p h T he ▸ hy

end
end CharTwo.Local.Fractions
