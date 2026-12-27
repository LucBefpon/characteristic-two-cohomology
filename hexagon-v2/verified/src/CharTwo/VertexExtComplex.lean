import CharTwo.VertexGorensteinCriterion
import CharTwo.CanonicalResolution

/-!
# Ext against the ring via the ordinary coinduced resolution

Here the injective terms are the entire coinduced modules. There is
no grading or support condition. Apply Hom from an arbitrary module
and form the cohomology of the resulting cochain complex.
-/

noncomputable section
namespace CharTwo.Canonical
open Vertex.Injective Bar
set_option autoImplicit false

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]
    (X : Type) [AddCommGroup X] [Module R X]

def homD (n : ℕ) : (X →ₗ[R] I K R n) →ₗ[R] (X →ₗ[R] I K R (n+1)) where
  toFun z := (differential K R n).comp z
  map_add' z w := LinearMap.ext fun x => map_add (differential K R n) (z x) (w x)
  map_smul' c z := LinearMap.ext fun x => map_smul (differential K R n) c (z x)

def extCycles (n : ℕ) : Submodule R (X →ₗ[R] I K R (n+1)) :=
  (homD K R X (n+1)).ker

def extBoundaries (n : ℕ) : Submodule R (extCycles K R X n) :=
  if n = 0 then ⊥ else (homD K R X n).range.comap (extCycles K R X n).subtype

abbrev Ext (n : ℕ) := ↥(extCycles K R X n) ⧸ extBoundaries K R X n

variable {K R X}

theorem mem_extCycles {n : ℕ} (z : X →ₗ[R] I K R (n+1)) :
    z ∈ extCycles K R X n ↔ ∀ x, differential K R (n+1) (z x) = 0 := by
  rw [extCycles,LinearMap.mem_ker]
  exact ⟨fun h x => LinearMap.congr_fun h x,fun h => LinearMap.ext h⟩

theorem mem_extBoundaries {n : ℕ} (z : extCycles K R X (n+1)) :
    z ∈ extBoundaries K R X (n+1) ↔ ∃ b : X →ₗ[R] I K R (n+1),
      ∀ x, differential K R (n+1) (b x) = z.val x := by
  rw [extBoundaries,ite_eq_right (Nat.succ_ne_zero _),Submodule.mem_comap,LinearMap.mem_range]
  exact ⟨fun ⟨b,hb⟩ => ⟨b,fun x => LinearMap.congr_fun hb x⟩,
    fun ⟨b,hb⟩ => ⟨b,LinearMap.ext hb⟩⟩

theorem ext_zero_iff {n : ℕ} :
    Subsingleton (Ext K R X (n+1)) ↔
      ∀ z : X →ₗ[R] I K R (n+2), (∀ x, differential K R (n+2) (z x) = 0) →
        ∃ b : X →ₗ[R] I K R (n+1), ∀ x, differential K R (n+1) (b x) = z x := by
  constructor
  · intro h z hz
    let y : extCycles K R X (n+1) := ⟨z,(mem_extCycles z).mpr hz⟩
    exact (mem_extBoundaries y).mp ((Submodule.Quotient.mk_eq_zero _).mp (h.elim _ _))
  intro h
  have he (x : Ext K R X (n+1)) : x = 0 := by
    obtain ⟨z,rfl⟩ := (extBoundaries K R X (n+1)).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((mem_extBoundaries z).mpr (h z.val ((mem_extCycles z.val).mp z.property)))
  exact ⟨fun x y => (he x).trans (he y).symm⟩

variable (K R) [CharP K 2]

abbrev cosyzygy (n : ℕ) := (differential K R n).range

theorem short (n : ℕ) :
    Short (cosyzygy K R n).subtype (differential K R (n+1)).rangeRestrict := by
  refine ⟨Subtype.val_injective,?_,?_⟩
  · rw [Submodule.range_subtype,LinearMap.ker_rangeRestrict]
    exact Canonical.exact K R n
  intro z
  obtain ⟨y,hy⟩ := z.property
  exact ⟨y,Subtype.ext hy⟩

theorem dimension_shift (n k : ℕ) :
    InjDimLE R (n+k) R ↔ InjDimLE R k (cosyzygy K R n) := by
  induction n generalizing k with
  | zero =>
    rw [zero_add]
    let e := LinearEquiv.ofInjective (differential K R 0) (start_injective K R)
    exact ⟨Vertex.Injective.equiv e.symm,Vertex.Injective.equiv e⟩
  | succ n ih =>
    rw [show n+1+k = n+(k+1) by omega,ih]
    exact (short K R n).shift_iff (injective K R n)

end CharTwo.Canonical
