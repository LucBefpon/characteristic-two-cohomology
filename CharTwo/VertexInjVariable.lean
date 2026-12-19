import CharTwo.VertexInjKernel
import CharTwo.VertexCoind

/-!
# Adding one polynomial variable

Over an algebra with basis 1,z,z²,…, every module is the kernel of
a surjection between two copies of its coinduction from the base ring.
The equation for a preimage is solved recursively on the powers of z.
-/

noncomputable section
namespace CharTwo.Vertex.Injective

open Bar
set_option autoImplicit false

variable {P R M : Type} [CommRing P] [CommRing R] [Algebra P R]
    [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower P R M]

namespace Coind

def variableAction (P : Type) [CommRing P] [Algebra P R] (M : Type) [AddCommGroup M]
    [Module R M] [Module P M] [IsScalarTower P R M] (z : R) : M →ₗ[P] M where
  toFun x := z • x
  map_add' _ _ := smul_add _ _ _
  map_smul' c x := by
    change z • (c • x) = c • z • x
    rw [← IsScalarTower.algebraMap_smul R c x,← IsScalarTower.algebraMap_smul R c (z • x),smul_comm]

def shift (P : Type) [CommRing P] [Algebra P R] (M : Type) [AddCommGroup M]
    [Module R M] [Module P M] [IsScalarTower P R M] (z : R) :
    Coind P R M →ₗ[R] Coind P R M :=
  z • LinearMap.id - post R (variableAction P M z)

theorem shift_apply (z : R) (f : Coind P R M) (x : R) :
    shift P M z f x = f (x*z) - z • f x := rfl

theorem shift_short (b : Module.Basis ℕ P R) (z : R) (hb : ∀ n, b n = z^n) :
    Short (adjoint (A := R) (LinearMap.id : M →ₗ[P] M)) (shift P M z) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h
    have he : (1:R) • x = (1:R) • y := congrArg (fun f : Coind P R M => f 1) h
    rwa [one_smul,one_smul] at he
  · apply SetLike.ext
    intro f
    rw [LinearMap.mem_range,LinearMap.mem_ker]
    constructor
    · rintro ⟨x,rfl⟩
      apply ext
      intro a
      change (a*z) • x - z • (a • x) = 0
      rw [mul_comm,mul_smul,sub_self]
    intro hf
    have recurrence (a : R) : f (a*z) = z • f a :=
      sub_eq_zero.mp (congrArg (fun h : Coind P R M => h a) hf)
    refine ⟨f 1,?_⟩
    change (adjoint (A := R) (LinearMap.id : M →ₗ[P] M) (f 1)).lin = f.lin
    apply b.ext
    intro n
    change b n • f 1 = f (b n)
    rw [hb]
    induction n with
    | zero => rw [pow_zero,one_smul]
    | succ n ih => rw [pow_succ,recurrence,← ih,mul_comm,mul_smul]
  intro g
  let v : ℕ → M := Nat.rec 0 (fun n x => g (z^n) + z • x)
  let f := ofLin (b.constr P v)
  have hf (n : ℕ) : f (z^n) = v n := by
    rw [← hb n]
    exact b.constr_basis _ _ _
  refine ⟨f,?_⟩
  change (shift P M z f).lin = g.lin
  apply b.ext
  intro n
  rw [hb,shift_apply,← pow_succ,hf,hf]
  exact add_sub_cancel_right _ _

end Coind

/-- Uniform injective dimension bound on all modules over this ring. -/
def AllLE (R : Type) [CommRing R] (n : ℕ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M], InjDimLE R n M

theorem add_variable {n : ℕ} (h : AllLE P n)
    (b : Module.Basis ℕ P R) (z : R) (hb : ∀ i, b i = z^i) : AllLE R (n+1) := by
  intro U _ _
  let : Module P U := Module.compHom U (algebraMap P R)
  let : IsScalarTower P R U := IsScalarTower.of_compHom P R U
  have hc := Coind.bound b (h U)
  exact (Coind.shift_short b z hb).kernel hc hc

end CharTwo.Vertex.Injective
