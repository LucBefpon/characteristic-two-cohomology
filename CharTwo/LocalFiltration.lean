import CharTwo.LocalClosedFiber
import CharTwo.Finite
import CharTwo.SymbolScalars
import Mathlib.RingTheory.ReesAlgebra

/-!
# Cochain orders on cycles and cohomology

The filtration on cycles is intersection with powers of the ideal
of the chosen point. Its image on cohomology is the filtration by
order of cycle representatives.
-/

namespace CharTwo.Local
noncomputable section
open Symbol

variable {A B : Type} [CommRing A] [CommRing B]
    {W : ℕ → Ideal A} [Filtration W] {U : ℕ → Ideal B} [Filtration U]

theorem mapRees_mono (f : A →+* B) (hf : ∀ n x, x ∈ W n → f x ∈ U n)
    {n : ℕ} {x : A} (hx : x ∈ W n) :
    mapRees f hf (mono W n x hx) = mono U n (f x) (hf n x hx) :=
  Subtype.ext (Polynomial.map_monomial f)

theorem mapRees_onto (f : A →+* B) (hf : ∀ n x, x ∈ W n → f x ∈ U n)
    (ho : ∀ n y, y ∈ U n → ∃ x ∈ W n, f x = y) :
    Function.Surjective (mapRees f hf) := by
  intro y
  change y ∈ (mapRees f hf).range
  rw [← sum_mono U y]
  apply Subring.sum_mem
  intro i hi
  obtain ⟨x, hx, hxy⟩ := ho i _ (coeff_mem U y i)
  refine ⟨mono W i x hx, ?_⟩
  rw [mapRees_mono]
  exact Subtype.ext (congrArg (Polynomial.monomial i) hxy)

variable {K Q : Type} [Field K] [CommRing Q] [Algebra K Q] (D : Differential K Q) (m : Ideal Q)

/-- The order on cycles. -/
def Z (n : ℕ) : Ideal D.cycles := Ideal.comap D.cycles.val.toRingHom (m ^ n)

theorem mem_Z {n : ℕ} {a : D.cycles} : a ∈ Z D m n ↔ a.val ∈ m ^ n := Iff.rfl

instance : Filtration (Z D m) where
  zero := by ext; simp [mem_Z]
  down _ _ h := Ideal.comap_mono (Ideal.pow_le_pow_right h)
  mul n k := Ideal.mul_le.mpr fun _ ha _ hb => mul_pow_mem ha hb

/-- The class has a representative of order at least n. -/
def L (n : ℕ) : Ideal D.H := (Z D m n).map D.cls.toRingHom

theorem mem_L {n : ℕ} {x : D.H} :
    x ∈ L D m n ↔ ∃ a : D.cycles, a.val ∈ m ^ n ∧ D.cls a = x :=
  Ideal.mem_map_iff_of_surjective D.cls.toRingHom D.cls_surjective

theorem class_mem_L (n : ℕ) (x : D.cycles) (h : x ∈ Z D m n) : D.cls x ∈ L D m n :=
  (mem_L D m).mpr ⟨x, h, rfl⟩

instance : Filtration (L D m) where
  zero := by
    apply top_unique
    intro x _
    obtain ⟨a, rfl⟩ := D.cls_surjective x
    exact class_mem_L D m 0 _ (mem_zero _ a)
  down _ _ h := Ideal.map_mono (Filtration.down h)
  mul n k := by
    rw [L, L, ← Ideal.map_mul]
    exact Ideal.map_mono (Filtration.mul _ _)

def grClass : Gr (Z D m) →+* Gr (L D m) :=
  mapGr D.cls.toRingHom (class_mem_L D m)

theorem grClass_term {n : ℕ} {x : D.cycles} (hx : x ∈ Z D m n) :
    grClass D m (term (Z D m) n x hx) =
      term (L D m) n (D.cls x) (class_mem_L D m n x hx) :=
  mapGr_term D.cls.toRingHom (class_mem_L D m) hx

theorem class_rees_surjective :
    Function.Surjective (mapRees D.cls.toRingHom (class_mem_L D m)) :=
  mapRees_onto _ _ fun _ _ h => (mem_L D m).mp h

theorem grClass_surjective : Function.Surjective (grClass D m) := by
  intro y
  obtain ⟨r, rfl⟩ := grMk_surjective _ y
  obtain ⟨p, rfl⟩ := class_rees_surjective D m r
  exact ⟨grMk _ p, rfl⟩

theorem grClass_zero_iff {n : ℕ} {x : D.cycles} (hx : x ∈ Z D m n) :
    grClass D m (term (Z D m) n x hx) = 0 ↔ ∃ y, D.d y - x.val ∈ m ^ (n+1) := by
  rw [grClass_term, term_eq_zero_iff, mem_L]
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨y, hy⟩ := D.cls_eq_iff.mp he.symm
    refine ⟨y, ?_⟩
    rw [hy, sub_right_comm, sub_self, zero_sub]
    exact Submodule.neg_mem _ hz
  · rintro ⟨y, hy⟩
    let z : D.cycles := ⟨D.d y, D.sq y⟩
    refine ⟨x - z, ?_, ?_⟩
    · change x.val - D.d y ∈ m ^ (n+1)
      rw [← neg_sub]
      exact (m ^ (n+1)).neg_mem hy
    · rw [map_sub, show D.cls z = 0 from D.exact_zero y, sub_zero]

end
end CharTwo.Local
