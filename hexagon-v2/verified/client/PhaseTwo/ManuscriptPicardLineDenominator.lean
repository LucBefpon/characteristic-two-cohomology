import PhaseTwo.ManuscriptPicardLineRay

/-! # Simultaneous denominators for finitely many projective coordinates -/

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

variable {B R : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]

def denominators (f : B →ₐ[K] R) (u : R) : Ideal B where
  carrier := {d | u * f d ∈ f.range}
  zero_mem' := by
    change u * f 0 ∈ f.range
    rw [map_zero,mul_zero]
    exact f.range.zero_mem
  add_mem' := by
    intro d e hd he
    change u * f (d+e) ∈ f.range
    rw [map_add,mul_add]
    exact f.range.add_mem hd he
  smul_mem' := by
    intro b d hd
    change u * f (b*d) ∈ f.range
    rw [map_mul,mul_left_comm]
    exact f.range.mul_mem (AlgHom.mem_range_self _ _) hd

theorem in_denominators {f : B →ₐ[K] R} {u : R} {d : B} :
    d ∈ denominators f u ↔ u * f d ∈ f.range := Iff.rfl

theorem raise {f : B →ₐ[K] R} {u : R} {d : B} (h : d ∈ denominators f u) (n : ℕ) :
    d^n ∈ denominators f (u^n) := by
  rw [in_denominators,map_pow,←mul_pow]
  exact f.range.pow_mem h _

theorem denominatorFamily {f : B →ₐ[K] R} [IsDomain R] (p : ℕ) (s : Finset R)
    (h : ∀ u ∈ s, ∃ (n : ℕ) (d : B), f d ≠ 0 ∧ d ∈ denominators f (u^(p^n : ℕ))) :
    ∃ (n : ℕ) (d : B), f d ≠ 0 ∧ ∀ u ∈ s, d ∈ denominators f (u^(p^n : ℕ)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,1,by rw [map_one]; exact one_ne_zero,by simp⟩
  | @insert u s hu ih =>
    obtain ⟨m,x,hx,hx'⟩ := h u (Finset.mem_insert_self _ _)
    obtain ⟨n,y,hy,hy'⟩ := ih (fun _ h' => h _ (Finset.mem_insert_of_mem h'))
    refine ⟨m+n,x^(p^n : ℕ)*y^(p^m : ℕ),by
      rw [map_mul,map_pow,map_pow];exact mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy),?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hs
    · rw [pow_add,pow_mul]
      exact Ideal.mul_mem_right _ _ (raise hx' _)
    rw [Nat.add_comm,pow_add,pow_mul]
    exact Ideal.mul_mem_left _ _ (raise (hy' v hs) _)

variable [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A]
    (h : Flag.RegularCoefficients ρ) (v : V)

theorem denominator (p : ℕ) [Fact p.Prime] [CharP K p] (hv : v ≠ 0)
    (ha : Fixed (Projective.line ρ v) a) :
    ∃ (n : ℕ) (d : pol K V), ray h v d ≠ 0 ∧ d ∈ denominators (ray h v) (C a ^ (p^n : ℕ)) := by
  obtain ⟨e,he⟩ := Module.Projective.exists_dual_ne_zero K hv
  obtain ⟨n,b,c,hc,hb⟩ := descend p (ray h v).range.val _
    Subtype.val_injective (constant_ray h v ha e)
  obtain ⟨x,hx⟩ := b.property
  obtain ⟨y,hy⟩ := c.property
  change ray h v x = b.val at hx
  change ray h v y = c.val at hy
  change b.val = (C a * ray h v (coord e)) ^ (p^n : ℕ) * c.val at hb
  refine ⟨n,coord e^(p^n : ℕ)*y,?_,?_⟩
  · rw [map_mul,map_pow,hy]
    exact mul_ne_zero (pow_ne_zero _ (ray_nonzero h v he)) (fun h => hc (Subtype.ext h))
  refine in_denominators.mpr ⟨x,?_⟩
  change ray h v x = _
  rw [hx,hb,mul_pow,mul_assoc,map_mul,map_pow,hy]

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
