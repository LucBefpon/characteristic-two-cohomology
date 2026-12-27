import CharTwo.BarTruncatedClassify
import CharTwo.BarStabilizerDifferential

/-!
# Bounding the tangent space of a fiber

A closed immersion gives an injection on tangent vectors. At a fiber
the image is killed by the differential of the structure map. We keep
only a lower bound on the image dimension, which can be supplied by
the derivatives of a group action.
-/

namespace CharTwo.Truncated
noncomputable section
set_option autoImplicit false
open CharTwo.Stabilizer

variable {K : Type} [Field K]

theorem kernel_bound {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W]
    (C : Submodule K U) (T : Submodule K V) (M : Submodule K W)
    (j : U →ₗ[K] V) (d : V →ₗ[K] W) (hj : Function.Injective j)
    (ht : ∀ x ∈ C, j x ∈ T) (hz : ∀ x ∈ C, d (j x) = 0)
    (hm : ∀ a ∈ M, ∃ b ∈ T, d b = a) [Module.Finite K T] :
    Module.finrank K M + Module.finrank K C ≤ Module.finrank K T := by
  let L := d.comp T.subtype
  let i : C →ₗ[K] T := (j.comp C.subtype).codRestrict T (fun x => ht _ x.property)
  let k : C →ₗ[K] LinearMap.ker L := i.codRestrict _ (fun x => hz _ x.property)
  have hinj : Function.Injective k := by
    intro x y he
    exact Subtype.ext (hj (congrArg (fun z : LinearMap.ker L => z.val.val) he))
  have hle : M ≤ LinearMap.range L := by
    intro a ha
    obtain ⟨b, hb, he⟩ := hm a ha
    exact ⟨⟨b, hb⟩, he⟩
  exact (Nat.add_le_add (Submodule.finrank_mono hle)
    (LinearMap.finrank_le_finrank_of_injective hinj)).trans
    (LinearMap.finrank_range_add_finrank_ker L).le

variable {B R H : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing H] [Algebra K H]

theorem tangent_bound {z : R →ₐ[K] K} {ι : Type} [Fintype ι] {x : ι → R}
    (h : Determines z x) :
    Module.Finite K (tangents z) ∧ Module.finrank K (tangents z) ≤ Fintype.card ι := by
  have hi := h.injective (tangents z) (fun _ hd => hd)
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi] at hr
  exact ⟨Module.Finite.of_injective _ hi, hr⟩

theorem fiber_bound (u : B →ₐ[K] R) (β : R →ₐ[K] H)
    (ε : H →ₐ[K] K) (z : R →ₐ[K] K) (hβ : Function.Surjective β)
    (hb : ∀ b, ∃ k : K, β (u b) = algebraMap K H k) (hε : ε.comp β = z)
    (M : Submodule K (Module.Dual K B))
    (hm : ∀ a ∈ M, ∃ v ∈ tangents z, restrict u v = a)
    [Module.Finite K (tangents z)] :
    Module.finrank K M + Module.finrank K (tangents ε) ≤ Module.finrank K (tangents z) := by
  refine kernel_bound (tangents ε) (tangents z) M (restrict β) (restrict u)
    (restrict_injective hβ) (fun _ hd => restrict_mem hε hd) ?_ hm
  intro d hd
  apply LinearMap.ext
  intro b
  obtain ⟨c, hc⟩ := hb b
  rw [restrict_apply, restrict_apply, hc, tangent_const hd]
  rfl

/-- The elementary square-zero test when the map from the base contains
all squares and specializes to constants. -/
theorem square_zero (u : B →ₐ[K] R) (β : R →ₐ[K] H)
    (ε : H →ₐ[K] K) (hβ : Function.Surjective β)
    (hb : ∀ b, ∃ k : K, β (u b) = algebraMap K H k)
    (hsq : ∀ r, ∃ b, u b = r ^ 2) (x : H) (hx : ε x = 0) : x ^ 2 = 0 := by
  obtain ⟨r, rfl⟩ := hβ x
  obtain ⟨b, he⟩ := hsq r
  obtain ⟨c, hc⟩ := hb b
  rw [he, map_pow] at hc
  have hc' := congrArg ε hc
  rw [map_pow, hx, pow_two, zero_mul, AlgHom.commutes, Algebra.algebraMap_self_apply] at hc'
  rw [hc, ← hc', map_zero]

end

end CharTwo.Truncated
