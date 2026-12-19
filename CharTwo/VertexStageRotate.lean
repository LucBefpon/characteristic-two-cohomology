import CharTwo.VertexStageShift

/-!
# Functoriality of dimension shift for regular families

Act on the coinduced complex on the left and precompose on the right.
For an arbitrary lift to a free cover this sends related cocycles
to related cocycles.
-/
namespace CharTwo.Canonical.Stage.Family
noncomputable section
open AffineGroup Direct
set_option autoImplicit false
variable {K R A M : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {L : Internal U}
    {X : G.AlgebraAction R} [AddCommGroup M] [Module K M] [Module R M]
    (Y : Family X M) (g : G.Point K) {n : ℕ}

def rotate (z : M →ₗ[R] I K R n) : M →ₗ[R] I K R n where
  toFun x := action X g n (z (Y.op g x))
  map_add' _ _ := by rw [map_add,map_add,map_add]
  map_smul' a x := by rw [Y.twist,map_smul,action_smul,act_inv_apply]; rfl

theorem rotate_apply (z : M →ₗ[R] I K R n) (x : M) :
    Y.rotate g z x = action X g n (z (Y.op g x)) := rfl

def cycle (z : extCycles K R M n) : extCycles K R M n :=
  ⟨Y.rotate g z.val,(mem_extCycles _).mpr fun x => by
    rw [rotate_apply,←action_d,(mem_extCycles _).mp z.property,map_zero]⟩

variable (P : Presentation L M) (F : Family X (P.index → R))
    (H : ∀ g x, P.form (F.op g x) = Y.op g (P.form x))

def pair (H : ∀ g x, P.form (F.op g x) = Y.op g (P.form x)) (t : lifts P n) :
    lifts P n :=
  ⟨(Y.cycle g t.val.1,F.rotate g t.val.2),fun r => by
    change differential K R (n+1) (F.rotate g t.val.2 r) =
      Y.rotate g t.val.1.val (P.form r)
    rw [rotate_apply,rotate_apply,←action_d,t.property,H]⟩

theorem pair_restrict (t : lifts P n) :
    restriction P n (Y.pair g P F H t) =
      (Y.restrict P F H).cycle g (restriction P n t) := rfl

theorem pair_up (t : lifts P n) :
    up P n (Y.pair g P F H t) = quotient K R M (n+1) (Y.cycle g t.val.1) := rfl

end
end CharTwo.Canonical.Stage.Family
