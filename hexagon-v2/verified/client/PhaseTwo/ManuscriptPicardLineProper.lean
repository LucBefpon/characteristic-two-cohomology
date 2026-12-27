import PhaseTwo.ManuscriptPicardLineTranslate

/-!
# Projective flag orbits and poles of invariant functions

The linear coordinates raised to powers are denominators.
Normalizing one largest coordinate to one then controls every pole.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace FlagImage

open CharTwo CharTwo.AffineGroup CharTwo.Projective CharTwo.Symbol
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {ρ : CharTwo.Symbol.Action K (G.Point K) V} {v : V} {D : Set V}
    {a : A} {p : ℕ}

variable [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A]
    (v : V) (d : LineOrbit ρ D)

theorem coordinate (p : ℕ) [Fact p.Prime] [CharP K p]
    (hv : v ∈ D) (hn : v ≠ 0) (ha : Fixed (Projective.line ρ v) a) :
    ∃ n : ℕ, ∀ u : V →ₗ[K] K, coord u ∈ (denominators (ray d.regular v) (C a ^ (p^n : ℕ))).radical := by
  let := d.finite
  let := pol_finite (K := K) (V := V)
  obtain ⟨n,hc⟩ := covers v p d hv hn ha
  let J := denominators (ray d.regular v) (C a ^ (p^n : ℕ))
  have hle : vanish K D ≤ J := by
    intro b hb
    have hz : ray d.regular v b = 0 := by
      apply test_zero K
      intro x
      rw [ray_apply]
      exact mem_vanish.mp hb _ (d.cone.stable _ _ _ hv)
    exact in_denominators.mpr (by rw [hz,mul_zero]; exact (ray d.regular v).range.zero_mem)
  refine ⟨n,fun u => (Vertex.vanishes_iff_radical K J _).mp ?_⟩
  intro t ht
  obtain ⟨x,hx⟩ := Projective.character t
  have hxD : x ∈ D := d.cone.closed fun f hf => by rw [←hx]; exact ht (hle hf)
  rw [hx]
  change u x = 0
  by_cases he : x = 0
  · rw [he,map_zero]
  obtain ⟨b,hb,hn⟩ := hc _ hxD he
  exact (hn ((hx b).symm.trans (ht hb))).elim

theorem bounded {L : Type} [Field L] [Algebra K L] (h : Flag.RegularCoefficients ρ)
    [Module.Finite K V] (j : A →ₐ[K] L) (hj : Function.Injective j) (hn : v ≠ 0)
    {m : ℕ} (hd : ∀ u : V →ₗ[K] K, coord u ∈ (denominators (ray h v) (C a ^ m)).radical) :
    IsIntegral K (j a ^ m) := by
  let r := j.toLinearMap.comp ((regular h v).pull.toLinearMap.comp coords)
  obtain ⟨e,he⟩ := Module.Projective.exists_dual_ne_zero K hn
  have hr : r e ≠ 0 := by
    change j ((regular h v).pull (coord e)) ≠ 0
    rw [map_ne_zero_iff j hj]
    intro hz
    have hb := ray_nonzero h v he
    rw [linear_ray,hz,map_zero,zero_mul] at hb
    exact hb rfl
  apply Valuative.integral
  intro P hp
  let I := {u : V →ₗ[K] K // r u ≠ 0}
  let : Nonempty I := ⟨⟨e,hr⟩⟩
  obtain ⟨u,hu⟩ := Valuative.maximum P hp r (fun i : I => i.val) (fun i => i.property)
  let t := eval₂AlgHom j (r u.val)⁻¹ (fun _ => Commute.all _ _)
  let q := t.comp (ray h v)
  have hq (w : V →ₗ[K] K) : q (coord w) = r w / r u.val := by
    rw [show q = _ from rfl,AlgHom.comp_apply,linear_ray,map_mul,div_eq_mul_inv]
    dsimp only [t]
    rw [eval₂AlgHom_apply,eval₂_C,eval₂AlgHom_apply,eval₂_X]
    rfl
  have hP (w : V →ₗ[K] K) : q (coord w) ∈ P := by
    rw [hq]
    by_cases hw : r w = 0
    · rw [hw,zero_div]; exact P.zero_mem
    exact hu ⟨w,hw⟩
  obtain ⟨n,h₀⟩ := hd u.val
  obtain ⟨b,hb⟩ := in_denominators.mp h₀
  change ray h v b = C a ^ m * ray h v (coord u.val ^ n) at hb
  have he : q b = j a ^ m := by
    have h₀ : q (coord u.val ^ n) = 1 := by rw [map_pow,hq,div_self u.property,one_pow]
    change t (ray h v b) = _
    rw [hb,map_mul,map_pow,show t (ray h v _) = 1 from h₀,mul_one]
    dsimp only [t]
    rw [eval₂AlgHom_apply,eval₂_C]
    rfl
  rw [←he]
  exact image_mem q P hP b

include d in
theorem epimorphic (p : ℕ) [Fact p.Prime] [CharP K p]
    (hv : v ∈ D) (hn : v ≠ 0) (ha : Fixed (Projective.line ρ v) a) :
    ∃ c : K, a = algebraMap K A c := by
  let := d.finite
  obtain ⟨n,hc⟩ := coordinate v d p hv hn ha
  let j := IsScalarTower.toAlgHom K A (FractionRing A)
  have hj : Function.Injective j := IsFractionRing.injective A _
  have hi := bounded v d.regular j hj hn hc
  obtain ⟨c,hc⟩ := scalar_of_integral (IsIntegral.of_pow
    (pow_pos (Fact.out : p.Prime).pos n) hi)
  exact ⟨c,hj (by rw [j.commutes,hc])⟩

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
