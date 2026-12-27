import PhaseTwo.ManuscriptChowPrime

/-!
# Finite or empty intersection over a principal open
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra Cardinal
variable [Algebra F R] [IsDomain R] [Algebra.FiniteType F R]
    [Algebra F A] [Algebra.FiniteType F A]

omit [Algebra.FiniteType F A] in
theorem generic_algebraic [Algebra R A] [IsScalarTower F R A]
    (h : trdeg F A ≤ trdeg F R) : Algebra.IsAlgebraic R A := by
  by_cases hi : Function.Injective (algebraMap R A)
  · let : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hi
    have hle := (trdeg_add_le (R := F) (S := R) (A := A)).trans h
    have hfin : trdeg F R < ℵ₀ := trdeg_lt_aleph0_of_finiteType
    apply trdeg_eq_zero_iff.mp
    by_contra hn
    have hh : trdeg F R + 1 ≤ trdeg F R :=
      (add_le_add_right (Cardinal.one_le_iff_ne_zero.mpr hn) _).trans hle
    obtain ⟨n,he⟩ := lt_aleph0.mp hfin
    rw [he] at hh
    exact (Nat.not_succ_le_self n) (by exact_mod_cast hh)
  exact Algebra.isAlgebraic_of_not_injective hi

def Over (i : R →ₐ[F] A) (z : R →ₐ[F] F) [Algebra F B] (q : A →ₐ[F] B) :=
  ∀ x, q (i x) = algebraMap F B (z x)

theorem generic_finite (i : R →ₐ[F] A) (h : trdeg F A ≤ trdeg F R) :
    ∃ s : R, s ≠ 0 ∧ ∀ (z : R →ₐ[F] F), z s ≠ 0 →
      ∀ (B : Type) [CommRing B] [Algebra F B] (q : A →ₐ[F] B),
        Function.Surjective q → Over i z q → Module.Finite F B := by
  let := i.toAlgebra
  let : IsScalarTower F R A := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  let : Algebra.IsAlgebraic R A := generic_algebraic h
  obtain ⟨v,hv⟩ := Algebra.FiniteType.out (R := F) (A := A)
  obtain ⟨s,hs,hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples R v
  refine ⟨s,hs,?_⟩
  intro z hz B _ _ q hq hg
  have hu (x : A) (hx : x ∈ v) : IsIntegral F (q x) := by
    have hh := IsIntegral.map_of_comp_eq z.toRingHom q.toRingHom
      (RingHom.ext fun x => (hg x).symm) (hint x hx)
    change IsIntegral F (q (s • x)) at hh
    rw [Algebra.smul_def,map_mul,show algebraMap R A s = i s from rfl,hg,← Algebra.smul_def] at hh
    simpa only [inv_smul_smul₀ hz] using hh.smul (z s)⁻¹
  let M := Algebra.adjoin F (q '' (v : Set A))
  have hm : Algebra.adjoin F (v : Set A) ≤ M.comap q := by
    apply Algebra.adjoin_le
    exact fun x hx => Algebra.subset_adjoin ⟨x,hx,rfl⟩
  rw [hv] at hm
  let : Module.Finite F M := Algebra.finite_adjoin_of_finite_of_isIntegral
    (v.finite_toSet.image q) (by rintro _ ⟨x,hx,rfl⟩; exact hu x hx)
  apply Module.Finite.of_surjective M.val.toLinearMap
  intro y
  obtain ⟨x,rfl⟩ := hq y
  exact ⟨⟨q x,hm (show x ∈ (⊤ : Subalgebra F A) from trivial)⟩,rfl⟩

omit [IsDomain R] [Algebra.FiniteType F A] [Algebra.FiniteType F R] in
theorem generic_empty (i : R →ₐ[F] A) (h : trdeg F A < trdeg F R) :
    ∃ s : R, s ≠ 0 ∧ ∀ (z : R →ₐ[F] F), z s ≠ 0 →
      ∀ (B : Type) [CommRing B] [Algebra F B] (q : A →ₐ[F] B),
        Over i z q → Subsingleton B := by
  have hi : ¬Function.Injective i := fun hi => h.not_ge (trdeg_le_of_injective _ hi)
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨s,hs,hne⟩ := hi
  refine ⟨s,hne,?_⟩
  intro z hz B _ _ q hg
  have hx := hg s
  rw [hs,map_zero] at hx
  rcases subsingleton_or_nontrivial B with hB|hB
  · exact hB
  exact (hz ((map_eq_zero_iff _ (algebraMap F B).injective).mp hx.symm)).elim

end
end PhaseTwo.ManuscriptChow
