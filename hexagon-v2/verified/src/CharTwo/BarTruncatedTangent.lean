import CharTwo.BarStabilizerChart

/-!
# Tangent and cotangent coordinates for pointed affine schemes

The tangent space is the actual space of derivations at the given
augmentation. No group structure is imposed on a fiber.
-/

namespace CharTwo.Truncated
noncomputable section
set_option autoImplicit false
open CharTwo.Stabilizer

variable {K H R : Type} [Field K] [CommRing H] [Algebra K H]
    [CommRing R] [Algebra K R]

/-- The tangent space of a pointed algebra, with coefficients in K. -/
def tangents (ε : H →ₐ[K] K) : Submodule K (Module.Dual K H) where
  carrier := {d | Tangent ε d}
  zero_mem' := by
    intro x y
    simp
  add_mem' := by
    intro u v hu hv x y
    simp only [LinearMap.add_apply, hu x y, hv x y, smul_add]
    abel
  smul_mem' := by
    intro a u hu x y
    simp only [LinearMap.smul_apply, hu x y, smul_eq_mul]
    ring

theorem mem_tangents {ε : H →ₐ[K] K} {d : Module.Dual K H} :
    d ∈ tangents ε ↔ Tangent ε d := Iff.rfl

theorem tangent_const {ε : H →ₐ[K] K} {d : Module.Dual K H} (hd : d ∈ tangents ε)
    (a : K) : d (algebraMap K H a) = 0 :=
  (mem_tangents.mp hd).ker.algebraMap_mem a

/-- Precomposition on all linear functionals. -/
def restrict (β : R →ₐ[K] H) : Module.Dual K H →ₗ[K] Module.Dual K R where
  toFun d := d.comp β.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_apply (β : R →ₐ[K] H) (d : Module.Dual K H) (a : R) :
    restrict β d a = d (β a) := rfl

theorem restrict_injective {β : R →ₐ[K] H} (hβ : Function.Surjective β) :
    Function.Injective (restrict β) := by
  intro d d' he
  apply LinearMap.ext
  intro a
  obtain ⟨b, rfl⟩ := hβ a
  exact DFunLike.congr_fun he b

theorem restrict_mem {ε : H →ₐ[K] K} {z : R →ₐ[K] K} {β : R →ₐ[K] H}
    (hz : ε.comp β = z) {d : Module.Dual K H} (hd : d ∈ tangents ε) :
    restrict β d ∈ tangents z := by
  subst z
  intro a b
  rw [restrict_apply, map_mul, hd]
  rfl

variable (ε : H →ₐ[K] K)

def center (a : H) : H := a - algebraMap K H (ε a)

theorem center_mem (a : H) : center ε a ∈ RingHom.ker ε := by
  rw [RingHom.mem_ker, center, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]

theorem tangent_center (u : tangents ε) (a : H) : u.val (center ε a) = u.val a := by
  rw [center, map_sub, tangent_const u.property, sub_zero]

theorem cotangent [Module.Finite K H] (f : Module.Dual K (tangents ε)) :
    ∃ x : H, ε x = 0 ∧ ∀ u : tangents ε, u.val x = f u := by
  obtain ⟨g, hg⟩ := f.exists_extend
  obtain ⟨x, hx⟩ := (Module.evalEquiv K H).surjective g
  refine ⟨center ε x, center_mem ε x, ?_⟩
  intro u
  rw [tangent_center, ← LinearMap.congr_fun hg u]
  exact LinearMap.congr_fun hx u.val

/-- A minimal list of augmented functions detecting tangent vectors. -/
theorem parameters [Module.Finite K H] :
    ∃ x : Fin (Module.finrank K (tangents ε)) → H,
      (∀ i, ε (x i) = 0) ∧
      ∀ d ∈ tangents ε, (∀ i, d (x i) = 0) → d = 0 := by
  let : Module.Free K (tangents ε) := Module.Free.of_divisionRing K (tangents ε)
  let b := Module.finBasis K (tangents ε)
  choose x hx he using fun i => cotangent ε (b.coord i)
  refine ⟨x, hx, ?_⟩
  intro d hd h
  have e : (⟨d, hd⟩ : tangents ε) = 0 := by
    apply b.ext_elem
    intro i
    rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply, ← he]
    exact h i
  exact congrArg Subtype.val e

end

end CharTwo.Truncated
