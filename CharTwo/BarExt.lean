import CharTwo.BarHomotopy
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The endomorphism model of Ext and the normalized cup product

We use the injective resolution proved exact in `BarResolution`. Its
endomorphisms commute with the differential exactly when they are
cycles. Modding out by chain homotopy gives the derived endomorphism
ring, with product induced by composition. The map `extEquiv` from
normalized bar cohomology to this ring preserves every graded piece.
-/

namespace CharTwo.Bar.Resolution
noncomputable section

variable {K A : Type} [Field K] [CharP K 2] [Ring A] [Algebra K A]
  [Module.Finite K A] (ε : A →ₐ[K] K)

/-- Algebra of chain endomorphisms. -/
def chainMaps : Subalgebra K (E ε) where
  carrier := {F | diff ε F = 0}
  zero_mem' := map_zero _
  one_mem' := diff_one ε
  add_mem' := by
    intro F G hF hG
    change diff ε (F + G) = 0
    rw [map_add, show diff ε F = 0 from hF, show diff ε G = 0 from hG, zero_add]
  mul_mem' := by
    intro F G hF hG
    change diff ε (F * G) = 0
    rw [diff_mul, show diff ε F = 0 from hF, show diff ε G = 0 from hG, zero_mul,
      mul_zero, zero_add]
  algebraMap_mem' c := by
    change diff ε (algebraMap K (E ε) c) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, diff_one, smul_zero]

@[simp] theorem diff_chainMap (F : chainMaps ε) : diff ε F.val = 0 := F.property

theorem chainMaps_iff (F : E ε) :
    F ∈ chainMaps ε ↔ ∀ x, δ ε (F x) = F (δ ε x) := is_cycle ε F

/-- Endomorphisms homotopic to zero. -/
def nullMaps : Ideal (chainMaps ε) where
  carrier := {F | ∃ S, diff ε S = F.val}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro F G ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨S + T, (map_add _ _ _).trans (congrArg₂ (· + ·) hS hT)⟩
  smul_mem' := by
    rintro F G ⟨T, hT⟩
    exact ⟨F.val * T, by rw [diff_mul, diff_chainMap, zero_mul, zero_add, hT]; rfl⟩

instance : (nullMaps ε).IsTwoSided where
  mul_mem_of_left := by
    rintro F G ⟨S, hS⟩
    exact ⟨S * G.val, by rw [diff_mul, diff_chainMap, mul_zero, add_zero, hS]; rfl⟩

/-- Ext of the augmentation module with itself, computed by chain
endomorphisms of its injective resolution modulo homotopy. -/
abbrev Ext := ↥(chainMaps ε) ⧸ nullMaps ε

def homotopyClass : chainMaps ε →ₐ[K] Ext ε := Ideal.Quotient.mkₐ K (nullMaps ε)

theorem class_surjective : Function.Surjective (homotopyClass ε) :=
  Ideal.Quotient.mkₐ_surjective K (nullMaps ε)

theorem class_eq_iff {F G : chainMaps ε} :
    homotopyClass ε F = homotopyClass ε G ↔ ∃ S, diff ε S = F.val - G.val :=
  Ideal.Quotient.eq

theorem class_zero_iff {F : chainMaps ε} :
    homotopyClass ε F = 0 ↔ ∃ S, diff ε S = F.val := Ideal.Quotient.eq_zero_iff_mem

theorem class_composition (F G : chainMaps ε) :
    homotopyClass ε F * homotopyClass ε G = homotopyClass ε (F * G) :=
  (map_mul _ _ _).symm

/-- Left cup lifts restricted to cycles. -/
def liftCycles : cycles K (V ε) →ₐ[K] chainMaps ε :=
  ((lift ε).comp (cycles K (V ε)).val).codRestrict _ fun f => by
    change diff ε (lift ε f.val) = 0
    rw [diff_lift, d_cycle, map_zero]

/-- The cup product map into the endomorphism quotient. -/
def toExt : augmented ε →ₐ[K] Ext ε :=
  Ideal.Quotient.liftₐ (boundaries K (V ε))
    ((homotopyClass ε).comp (liftCycles ε)) <| by
      rintro z ⟨f, hf⟩
      apply (class_zero_iff ε).mpr
      exact ⟨lift ε f, (diff_lift ε f).trans (congrArg (lift ε) hf)⟩

@[simp] theorem toExt_cls (f : cycles K (V ε)) :
    toExt ε (cls K (V ε) f) = homotopyClass ε (liftCycles ε f) := rfl

theorem toExt_injective : Function.Injective (toExt ε) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f, rfl⟩ := cls_surjective K (V ε) x
  obtain ⟨S, hS⟩ := (class_zero_iff ε).mp ((toExt_cls ε f).symm.trans hx)
  change diff ε S = lift ε f.val at hS
  exact cls_eq_zero_iff.mpr ⟨base ε S, by rw [← base_diff, hS, base_lift]⟩

theorem base_cycle (F : chainMaps ε) : base ε F.val ∈ cycles K (V ε) := by
  rw [mem_cycles, ← base_diff, diff_chainMap, map_zero]

theorem toExt_base (F : chainMaps ε) :
    toExt ε (cls K (V ε) ⟨base ε F.val, base_cycle ε F⟩) = homotopyClass ε F := by
  obtain ⟨S, hS, _⟩ := homotopic_lift ε (diff_chainMap ε F)
  rw [toExt_cls]
  exact ((class_eq_iff ε).mpr ⟨S, hS⟩).symm

theorem toExt_surjective : Function.Surjective (toExt ε) := by
  intro x
  obtain ⟨F, rfl⟩ := class_surjective ε x
  exact ⟨_, toExt_base ε F⟩

/-- The normalized bar cup product agrees with derived composition. -/
def extEquiv : augmented ε ≃ₐ[K] Ext ε :=
  AlgEquiv.ofBijective (toExt ε) ⟨toExt_injective ε, toExt_surjective ε⟩

@[simp] theorem extEquiv_cls (f : cycles K (V ε)) :
    extEquiv ε (cls K (V ε) f) = homotopyClass ε (liftCycles ε f) := rfl

/-- Homotopy classes having a representative that raises chain degree
by `q`. -/
def extDegree (q : ℕ) : Submodule K (Ext ε) where
  carrier := {x | ∃ F : chainMaps ε, Raises ε F.val q ∧ homotopyClass ε F = x}
  zero_mem' := ⟨0, fun _ _ _ => Submodule.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    exact ⟨F + G, fun n x hx => (term ε _).add_mem (hF n x hx) (hG n x hx), map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨F, hF, rfl⟩
    exact ⟨c • F, fun n x hx => (term ε _).smul_of_tower_mem c (hF n x hx), map_smul _ _ _⟩

theorem extEquiv_degree (q : ℕ) :
    (degree K (V ε) q).map (extEquiv ε).toLinearMap = extDegree ε q := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨f, hf, rfl⟩ := mem_degree.mp hx
    exact ⟨liftCycles ε f, lift_degree ε hf, rfl⟩
  · rintro _ ⟨F, hF, rfl⟩
    exact ⟨_, mem_degree.mpr ⟨⟨base ε F.val, base_cycle ε F⟩, base_mem ε hF, rfl⟩,
      toExt_base ε F⟩

end
end CharTwo.Bar.Resolution
