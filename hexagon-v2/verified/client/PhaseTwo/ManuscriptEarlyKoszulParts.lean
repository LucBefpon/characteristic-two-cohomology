import PhaseTwo.ManuscriptEarlyKoszulDegrees

/-! # Multigraded pieces of a section ring and its modules -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]

/-- Negative coordinates represent zero pieces, including before a degree shift. -/
structure RingParts (K A I : Type) [Field K] [CommRing A] [Algebra K A] where
  part : D I → Submodule K A
  zero : part 0 = Submodule.span K {1}
  mul {a b} {u v} : u ∈ part a → v ∈ part b → u*v ∈ part (a+b)
  pos {a u} : u ∈ part a → u ≠ 0 → 0 ≤ a
  finite (a) : Module.Finite K (part a)

instance : CoeFun (RingParts K A I) fun _ => D I → Submodule K A := ⟨RingParts.part⟩

structure Parts (R : RingParts K A I) (B : Type) [AddCommGroup B] [Module K B] [Module A B] where
  part : D I → Submodule K B
  mul {a b} {u : A} {v : B} : u ∈ R a → v ∈ part b → u • v ∈ part (a+b)
  pos {a v} : v ∈ part a → v ≠ 0 → 0 ≤ a
  finite (a) : Module.Finite K (part a)

variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

variable {R : RingParts K A I} {a b c : D I} {M : Parts R B}

instance : CoeFun (Parts R B) fun _ => D I → Submodule K B := ⟨Parts.part⟩

def RingParts.reg (R : RingParts K A I) : Parts R A :=
  ⟨R.part,fun hu hv => R.mul hu hv,fun hu hn => R.pos hu hn,R.finite⟩

omit [Fintype I] in
theorem RingParts.unit (R : RingParts K A I) : (1:A) ∈ R 0 := by
  rw [R.zero]
  exact Submodule.subset_span rfl

omit [Fintype I] in
theorem RingParts.reg_apply (R : RingParts K A I) (a : D I) : R.reg a = R a := rfl

omit [Fintype I] [IsScalarTower K A B] in
theorem Parts.mul_at {x : A} {y : B} (hx : x ∈ R a) (hy : y ∈ M b) (he : a+b = c) :
    x • y ∈ M c := he ▸ M.mul hx hy

omit [Fintype I] [IsScalarTower K A B] in
theorem Parts.of_neg {x : B} (hx : x ∈ M a) (ha : ¬ 0 ≤ a) : x = 0 :=
  Classical.byContradiction fun h => ha (M.pos hx h)

omit [Fintype I] in
theorem RingParts.mul_at {x y : A} (hx : x ∈ R a) (hy : y ∈ R b) (he : a+b = c) :
    x * y ∈ R c := he ▸ R.mul hx hy

def Parts.shift (M : Parts R B) (u : D I) (hu : 0 ≤ u) : Parts R B where
  part a := M (a-u)
  mul := fun {a b x y} hx hy => M.mul_at hx hy (by abel : a+(b-u)=(a+b)-u)
  pos := fun hx hn => hu.trans (sub_nonneg.mp (M.pos hx hn))
  finite a := M.finite (a-u)

end
end PhaseTwo.Manuscript.Koszul
