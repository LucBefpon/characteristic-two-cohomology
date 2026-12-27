import CharTwo.LocalDerivation

/-!
# Clearing denominators of cycles and boundaries

Localization of a polynomial differential algebra gives cohomology
classes represented by fractions of cycles. A class becoming zero has
a global primitive after multiplication by a cycle denominator.
-/

namespace CharTwo.Local.Fractions
noncomputable section

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [IsDomain A] (D : Differential K A) (m : Ideal A) [m.IsPrime] (S : Type)
    [CommRing S] [Algebra A S] [IsLocalization m.primeCompl S]
    [Algebra K S] [IsScalarTower K A S]

local notation "φ" => algebraMap A S
local notation "E" => localized D m S

def pushZ := D.mapCycles (E) (IsScalarTower.toAlgHom K A S) (localized_map D m S)

def push := D.map (E) (IsScalarTower.toAlgHom K A S) (localized_map D m S)

theorem pushZ_val (z : D.cycles) : (pushZ D m S z).val = φ z.val := rfl

theorem push_cls (z : D.cycles) : push D m S (D.cls z) = (E).cls (pushZ D m S z) := rfl

theorem push_unit (z : D.cycles) (hz : z.val ∉ m) : IsUnit (push D m S (D.cls z)) := by
  rw [push_cls]
  apply IsUnit.map
  have hu : IsUnit (φ z.val) := IsLocalization.map_units S (⟨z.val, hz⟩ : m.primeCompl)
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp hu
  have h := congrArg (E).d ha
  rw [(E).product, localized_map, D.d_cycle, map_zero, mul_zero, add_zero,
    Derivation.map_one_eq_zero] at h
  have hc : (E).d a = 0 := hu.mul_left_cancel (h.trans (mul_zero _).symm)
  exact isUnit_iff_exists_inv.mpr ⟨⟨a, hc⟩, Subtype.ext ha⟩

theorem clear_boundary (z : D.cycles) (hz : push D m S (D.cls z) = 0) :
    ∃ s : D.cycles, s.val ∉ m ∧ D.cls z * D.cls s = 0 := by
  rw [push_cls, (E).cls_eq_zero_iff] at hz
  obtain ⟨x, hx⟩ := hz
  obtain ⟨a, s, hs, he⟩ := represent D m x
  refine ⟨s, hs, ?_⟩
  rw [← map_mul, D.cls_eq_zero_iff]
  refine ⟨a, IsLocalization.injective S m.primeCompl_le_nonZeroDivisors ?_⟩
  change φ (D.d a) = φ (z.val*s.val)
  have hd : (E).d x * φ s.val = φ (D.d a) := d_spec D m (s := s) hs he
  rw [← hd, hx, pushZ_val, map_mul]

/-- Classes up to a prescribed order can be represented with a
numerator of that order and a cycle denominator. -/
theorem clear_class {n : ℕ} {x : (E).H} (hx : x ∈ L (E) (m.map (φ)) n) :
    ∃ (a s : D.cycles), s.val ∉ m ∧ a.val ∈ m ^ n ∧
      x * push D m S (D.cls s) = push D m S (D.cls a) := by
  obtain ⟨z, hz, rfl⟩ := (mem_L _ _).mp hx
  rw [← Ideal.map_pow] at hz
  obtain ⟨a, s, hs, ha, he⟩ := represent_order D m hz
  have hc : D.d a = 0 := by
    apply IsLocalization.injective S m.primeCompl_le_nonZeroDivisors
    have hd : (E).d z.val * φ s.val = φ (D.d a) := d_spec D m (s := s) hs he
    rw [← hd, (E).d_cycle, zero_mul, map_zero]
  refine ⟨⟨a, hc⟩, s, hs, ha, ?_⟩
  rw [push_cls, push_cls, ← map_mul]
  exact congrArg (E).cls (Subtype.ext he)

theorem push_order {n : ℕ} {a : D.H} (ha : a ∈ L D m n) :
    push D m S a ∈ L (E) (m.map (φ)) n := by
  obtain ⟨z, hz, rfl⟩ := (mem_L _ _).mp ha
  refine (mem_L _ _).mpr ⟨pushZ D m S z, ?_, rfl⟩
  rw [pushZ_val, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hz

end
end CharTwo.Local.Fractions
