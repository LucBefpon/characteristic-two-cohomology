import CharTwo.Intersection
import CharTwo.CupAction

/-!
# Separation of the order filtration from the domain property

The norm map is a ring homomorphism even though it has Frobenius scalar
action. Taking the square of a filtered Tate class puts it into a high
power of the maximal ideal at the identity, regardless of which fixed
representative witnessed membership.
-/
namespace CharTwo.AffineGroup
open Symbol
open Frontier.Tate (normMap norm_fixed_square)
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  (G : AffineGroup K A)

def tateCounit : G.T →ₐ[K] K :=
  ((G.involutionPoints (R := K)).symm ⟨1, one_pow 2⟩).comp G.evalT

theorem tateCounit_cls (a : Frontier.Tate.fixedRing G.σ.toRingHom) :
    G.tateCounit (cls G.σ.toRingHom a) = G.ε a.val := rfl

theorem F_one : G.F 1 = RingHom.ker G.tateCounit := by
  ext x
  rw [RingHom.mem_ker]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [tateCounit_cls]
    rwa [pow_one, mem_m] at ha
  · intro h
    obtain ⟨a, rfl⟩ := cls_surjective _ x
    exact cls_mem_F (by rw [pow_one, mem_m]; exact h)

theorem F_one_proper : G.F 1 ≠ ⊤ := by
  rw [F_one]
  exact RingHom.ker_ne_top _

theorem norm_ideal_le : Ideal.map (normMap G.σ.toRingHom G.involutive) G.m ≤ G.F 1 := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  rw [F_one]
  change G.tateCounit (normMap G.σ.toRingHom G.involutive x) = 0
  change G.ε (x * G.σ x) = 0
  rw [map_mul, show G.ε x = 0 from hx, zero_mul]

theorem F_sq_adic {n : ℕ} {x : G.T} (hx : x ∈ G.F n) : x ^ 2 ∈ (G.F 1) ^ n := by
  obtain ⟨a, ha, rfl⟩ := hx
  have h := Ideal.mem_map_of_mem (normMap G.σ.toRingHom G.involutive) ha
  rw [Ideal.map_pow, norm_fixed_square] at h
  exact Ideal.pow_right_mono G.norm_ideal_le n h

variable [Algebra.FiniteType K A] [IsDomain G.T]

theorem tate_separated {x : G.T} (hx : ∀ n, x ∈ G.F n) : x = 0 := by
  let := G.T_finiteType
  let := Algebra.FiniteType.isNoetherianRing K G.T
  exact eq_zero_of_pow_eq_zero (adic_separated _ G.F_one_proper (fun n => G.F_sq_adic (hx n)))

theorem F_separated : (⨅ n, G.F n) = ⊥ :=
  bot_unique (fun _ hx => G.tate_separated (Ideal.mem_iInf.mp hx))

end
end CharTwo.AffineGroup
