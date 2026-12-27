import PhaseTwo.ManuscriptPicardDepthAvoidance
import PhaseTwo.RepJetTangent
import CharTwo.VertexOrbitOpenBase

/-!
# Smooth open subsets of the character fibre

Use the same infinitesimal lifting argument as in
`CharTwo.SmoothLift` and `ManuscriptPicardSmooth`, for smooth
charts with no group law. The operators prove both reducedness
and integral closedness on irreducible charts.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Depth

open CharTwo PhaseTwo.Rep

variable {K A P : Type} [Field K] [CommRing A] [Algebra K A] [CommRing P] [Algebra K P]

private theorem lift_pow (s : InfSmooth K A) (I : Ideal P) (f : A →ₐ[K] P ⧸ I) (n : ℕ) :
    ∃ g : A →ₐ[K] P ⧸ I ^ (n+1),
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_self (by omega : n+1 ≠ 0))).comp g = f := by
  induction n with
  | zero =>
    have e : I ^ (0+1) = I := pow_one I
    refine ⟨(Ideal.Quotient.factorₐ K e.ge).comp f, ?_⟩
    apply AlgHom.ext
    intro a
    simp only [AlgHom.comp_apply]
    obtain ⟨x, hx⟩ := Ideal.Quotient.mkₐ_surjective K I (f a)
    rw [← hx]
    rfl
  | succ n ih =>
    obtain ⟨f', rfl⟩ := ih
    let p : P ⧸ I ^ (n+1+1) →ₐ[K] P ⧸ I ^ (n+1) :=
      Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (Nat.le_succ _))
    have ps : Function.Surjective p := by
      intro y
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ z, rfl⟩
    have pk : ∀ x y, p x = 0 → p y = 0 → x * y = 0 := by
      intro x y hx hy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have ha : a ∈ I^(n+1) := Ideal.Quotient.eq_zero_iff_mem.mp hx
      have hb : b ∈ I^(n+1) := Ideal.Quotient.eq_zero_iff_mem.mp hy
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      apply Ideal.pow_le_pow_right (show n+1+1 ≤ (n+1)+(n+1) by omega)
      rw [pow_add]
      exact Ideal.mul_mem_mul ha hb
    obtain ⟨g, hg⟩ := s p ps pk f'
    refine ⟨g, ?_⟩
    rw [← hg]
    apply AlgHom.ext
    intro x
    simp only [AlgHom.comp_apply]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g x)
    rw [← ha]
    rfl

variable (q : ℕ) [Fact q.Prime]

private theorem powers (s : InfSmooth K A) [IsNoetherianRing P]
    (p : P →ₐ[K] A) (hp : Function.Surjective p) : Nonempty (PowerLift q p) := by
  let I := RingHom.ker p
  let e := Ideal.quotientKerAlgEquivOfSurjective hp
  obtain ⟨n, hn⟩ := exists_pow_le_powerRelations q I
  obtain ⟨g, hg⟩ := lift_pow s I e.symm.toAlgHom n
  let f := (Ideal.Quotient.factorₐ K ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans hn)).comp g
  choose r hr using fun a => Ideal.Quotient.mk_surjective (f a)
  refine ⟨⟨f, r, hr, fun a => ?_⟩⟩
  apply e.symm.injective
  rw [show e.symm (p (r a)) = Ideal.Quotient.mk I (r a) from
    Ideal.quotientKerAlgEquivOfSurjective_symm_apply _ _]
  have hv := DFunLike.congr_fun hg a
  change _ = e.symm a at hv
  rw [← hv, AlgHom.comp_apply]
  have he := congrArg (Ideal.Quotient.factorₐ K (powerRelations_le q I)) (hr a)
  unfold f at he
  rw [AlgHom.comp_apply] at he
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (g a)
  rw [← hz] at he ⊢
  exact he

theorem open_parts (q : ℕ) [Fact q.Prime] [CharP K q] [Algebra.FiniteType K A]
    (s : InfSmooth K A) : Nonempty (Parts q A) := by
  obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType K A)
  obtain ⟨r⟩ := powers q s p hp
  exact ⟨r.cartier ((Parts.field q K).polynomial _)⟩

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
