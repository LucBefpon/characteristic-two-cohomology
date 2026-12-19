import CharTwo.LocalFiltration
import Mathlib.Tactic.Ring

/-!
# The localized differential on cochains

A denominator can always be squared. This gives representatives whose
denominators are cycles, so the differential acts on the numerator.
The construction also proves independence of representatives.
-/

namespace CharTwo.Local.Fractions
noncomputable section

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    (D : Differential K A) (m : Ideal A) [m.IsPrime] {S : Type} [CommRing S]
    [Algebra A S] [IsLocalization m.primeCompl S]

local notation "φ" => algebraMap A S

/-- A representative of a given order with a cycle denominator. -/
theorem represent_order {x : S} {n : ℕ} (h : x ∈ (m ^ n).map (φ)) :
    ∃ (a : A) (s : D.cycles), s.val ∉ m ∧ a ∈ m ^ n ∧ x * φ s.val = φ a := by
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, he⟩ :=
    (IsLocalization.mem_map_algebraMap_iff m.primeCompl S).mp h
  change x * φ s = φ a at he
  refine ⟨a * s, ⟨s ^ 2, D.sq_cycle s⟩, m.primeCompl.pow_mem hs 2,
    (m ^ n).mul_mem_right _ ha, ?_⟩
  change x * φ (s ^ 2) = _
  rw [pow_two, map_mul, ← mul_assoc, he, map_mul]

theorem represent (x : S) :
    ∃ (a : A) (s : D.cycles), s.val ∉ m ∧ x * φ s.val = φ a := by
  have hx : x ∈ (m ^ 0).map (φ) := by rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]; trivial
  obtain ⟨a, s, hs, _, he⟩ := represent_order D m hx
  exact ⟨a, s, hs, he⟩

variable [IsDomain A]

theorem exists_d (x : S) :
    ∃ y : S, ∀ (a : A) (s : D.cycles), s.val ∉ m → x * φ s.val = φ a → y * φ s.val = φ (D.d a) := by
  obtain ⟨a, s, hs, he⟩ := represent D m x
  let t : m.primeCompl := ⟨s.val, hs⟩
  let y := IsLocalization.mk' S (D.d a) t
  have hy : y * φ s.val = φ (D.d a) := IsLocalization.mk'_spec S _ t
  refine ⟨y, ?_⟩
  intro b r _ hr
  have h : a * r.val = b * s.val := by
    apply IsLocalization.injective S m.primeCompl_le_nonZeroDivisors
    rw [map_mul, map_mul, ← he, ← hr, mul_right_comm]
  have hh := congrArg D.d h
  rw [D.product, D.product, D.d_cycle, D.d_cycle, mul_zero, mul_zero, zero_add,
    zero_add, mul_comm r.val, mul_comm s.val] at hh
  apply (IsLocalization.map_units S t).mul_right_cancel
  change y * φ r.val * φ s.val = φ (D.d b) * φ s.val
  rw [mul_right_comm, hy, ← map_mul, hh, map_mul]

def d (x : S) : S := (exists_d D m x).choose

theorem d_spec {x : S} {a : A} {s : D.cycles} (hs : s.val ∉ m) (h : x * φ s.val = φ a) :
    d D m x * φ s.val = φ (D.d a) := (exists_d D m x).choose_spec a s hs h

theorem d_map (a : A) : d D m (φ a) = φ (D.d a) := by
  have h : φ a * φ (1 : A) = φ a := by rw [map_one, mul_one]
  simpa using d_spec D m (s := 1) (Ideal.one_notMem _ ) h

theorem d_add (x y : S) : d D m (x+y) = d D m x + d D m y := by
  obtain ⟨a, s, hs, he⟩ := represent D m x
  obtain ⟨b, t, ht, hf⟩ := represent D m y
  have hm : (s*t).val ∉ m := m.primeCompl.mul_mem hs ht
  have h : (x+y) * φ (s*t).val = φ (a*t.val + b*s.val) := by
    change _ * φ (s.val*t.val) = _
    rw [map_mul, add_mul, ← mul_assoc, he, mul_comm (φ s.val), ← mul_assoc, hf,
      map_add, map_mul, map_mul]
  apply (IsLocalization.map_units S (⟨(s*t).val, hm⟩ : m.primeCompl)).mul_right_cancel
  change _ * φ (s*t).val = _ * φ (s*t).val
  rw [d_spec D m (s := s*t) hm h, map_add, D.product, D.product, D.d_cycle, D.d_cycle,
    mul_zero, mul_zero, zero_add, zero_add, map_add, map_mul, map_mul]
  change _ = _ * φ (s.val*t.val)
  rw [map_mul, add_mul, ← mul_assoc, d_spec D m (s := s) hs he,
    mul_comm (φ s.val) (φ t.val), ← mul_assoc, d_spec D m (s := t) ht hf]
  ring

theorem d_mul (x y : S) : d D m (x*y) = x * d D m y + y * d D m x := by
  obtain ⟨a, s, hs, he⟩ := represent D m x
  obtain ⟨b, t, ht, hf⟩ := represent D m y
  have hm : (s*t).val ∉ m := m.primeCompl.mul_mem hs ht
  have h : (x*y) * φ (s*t).val = φ (a*b) := by
    change _ * φ (s.val*t.val) = _
    rw [map_mul, mul_mul_mul_comm, he, hf, map_mul]
  apply (IsLocalization.map_units S (⟨(s*t).val, hm⟩ : m.primeCompl)).mul_right_cancel
  change _ * φ (s*t).val = _ * φ (s*t).val
  rw [d_spec D m (s := s*t) hm h, D.product, map_add, map_mul, map_mul]
  change _ = _ * φ (s.val*t.val)
  rw [map_mul, add_mul, mul_mul_mul_comm x, he, d_spec D m (s := t) ht hf,
    mul_comm (φ s.val) (φ t.val), mul_mul_mul_comm y, hf, d_spec D m (s := s) hs he]

theorem d_sq (x : S) : d D m (d D m x) = 0 := by
  obtain ⟨a, s, hs, he⟩ := represent D m x
  apply (IsLocalization.map_units S (⟨s.val, hs⟩ : m.primeCompl)).mul_right_cancel
  change _ * φ s.val = _ * φ s.val
  rw [d_spec D m (s := s) hs (d_spec D m (s := s) hs he), D.sq, map_zero, zero_mul]

variable (S) [Algebra K S] [IsScalarTower K A S]

/-- The differential on the cochain localization itself. -/
def localized : Differential K S where
  d := {
    toFun := d D m
    map_add' := d_add D m
    map_smul' := by
      intro k x
      change d D m (k • x) = k • d D m x
      rw [Algebra.smul_def, Algebra.smul_def, d_mul, IsScalarTower.algebraMap_apply K A S,
        d_map, Derivation.map_algebraMap, map_zero, mul_zero, add_zero]
    map_one_eq_zero' := by
      change d D m (1 : S) = 0
      rw [← map_one (φ), d_map, Derivation.map_one_eq_zero, map_zero]
    leibniz' := d_mul D m }
  sq := d_sq D m

theorem localized_map (a : A) : (localized D m S).d (φ a) = φ (D.d a) := d_map D m a

end
end CharTwo.Local.Fractions
