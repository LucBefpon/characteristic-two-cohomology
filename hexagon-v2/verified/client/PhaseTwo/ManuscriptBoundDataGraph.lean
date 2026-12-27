import CharTwo.SymbolSubgroupSmooth
import Mathlib.FieldTheory.KummerPolynomial

/-! # Corollary 10.3, lifting qth powers in the generic field -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BorelLift

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] {p : R →ₐ[K] S} {f : L →ₐ[K] S}
  {D : Subalgebra K (L × R)} {q : ℕ}

/- As in SymbolFieldGraph, a partial lift is represented by its graph.
The prescribed lifts now include every qth power. -/
structure Graph (q : ℕ) (p : R →ₐ[K] S) (f : L →ₐ[K] S) (D : Subalgebra K (L × R)) : Prop where
  powers : ∀ x : L, ∀ y : R, p y = f x → (x^q,y^q) ∈ D
  reduces : ∀ z ∈ D, p z.2 = f z.1
  separates : ∀ z ∈ D, z.1 = 0 → z.2 = 0

theorem initial [Fact q.Prime] [CharP K q] (perfect : ∀ c : K, ∃ b, b^q = c)
    (hz : ∀ x y : R, p x = 0 → p y = 0 → x*y = 0) (f : L →ₐ[K] S) :
    ∃ D : Subalgebra K (L × R), Graph q p f D := by
  have hadd (x y : R) : (x+y)^q = x^q+y^q := by
    rcases subsingleton_or_nontrivial R with h|h
    · exact Subsingleton.elim _ _
    let := CharP.of_ringHom_of_ne_zero (algebraMap K R) q (Fact.out : q.Prime).ne_zero
    exact add_pow_char _ _ _
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) q (Fact.out : q.Prime).ne_zero
  let D : Subalgebra K (L × R) := {
    carrier := {z | ∃ x : L, ∃ y : R, p y = f x ∧ (x^q,y^q) = z}
    zero_mem' := ⟨0,0,by rw [map_zero,map_zero],by simp [(Fact.out : q.Prime).ne_zero]⟩
    one_mem' := ⟨1,1,by rw [map_one,map_one],by simp⟩
    add_mem' := by
      rintro _ _ ⟨x,y,h,rfl⟩ ⟨x',y',h',rfl⟩
      exact ⟨x+x',y+y',by rw [map_add,h,h',map_add],by rw [add_pow_char x x' q,hadd]; rfl⟩
    mul_mem' := by
      rintro _ _ ⟨x,y,h,rfl⟩ ⟨x',y',h',rfl⟩
      exact ⟨x*x',y*y',by rw [map_mul,h,h',map_mul],by rw [mul_pow,mul_pow]; rfl⟩
    algebraMap_mem' := by
      intro c
      obtain ⟨b,rfl⟩ := perfect c
      exact ⟨algebraMap K L b,algebraMap K R b,by rw [AlgHom.commutes,AlgHom.commutes],
        by rw [← map_pow,← map_pow];rfl⟩ }
  refine ⟨D,fun x y h => ⟨x,y,h,rfl⟩,?_,?_⟩
  · rintro _ ⟨x,y,h,rfl⟩
    change p (y^q) = f (x^q)
    rw [map_pow,h,map_pow]
  · rintro _ ⟨x,y,h,rfl⟩ h0
    have hx : x = 0 := eq_zero_of_pow_eq_zero (show x^q = 0 from h0)
    rw [hx,map_zero] at h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Fact.out : q.Prime).two_le
    change y^q = 0
    rw [hk,pow_add,sq,hz _ _ h h,zero_mul]

namespace Graph
variable (h : Graph q p f D)
include h

theorem fst_injective : Function.Injective (fun a : D => a.val.1) := by
  intro a b he
  apply Subtype.ext
  exact Prod.ext he (sub_eq_zero.mp (h.separates _ (D.sub_mem a.property b.property)
    (sub_eq_zero.mpr he)))

theorem field [Fact q.Prime] (hp : Function.Surjective p) : IsField D := by
  refine ⟨⟨0,1,fun he => zero_ne_one (α := L) (congrArg (fun a : D => a.val.1) he)⟩,
    mul_comm,?_⟩
  intro b hb
  have hn : b.val.1 ≠ 0 := fun he => hb (h.fst_injective he)
  obtain ⟨y,hy⟩ := hp (f b.val.1⁻¹)
  let c : D := ⟨_,h.powers _ _ hy⟩
  refine ⟨b^(q-1)*c,h.fst_injective ?_⟩
  change b.val.1 * (b.val.1^(q-1) * b.val.1⁻¹^q) = 1
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (Fact.out : q.Prime).pos,← mul_pow,
    mul_inv_cancel₀ hn,one_pow]

end Graph
end BorelLift

end
end PhaseTwo.ManuscriptBound
