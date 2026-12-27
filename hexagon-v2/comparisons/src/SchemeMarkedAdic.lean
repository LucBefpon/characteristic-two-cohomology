import SchemeMarkedLocal
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Comparing the marked inverse limit to mathlib's AdicCompletion

The cached Basic module exposes the completion as a module of compatible
families. We prove a linear equivalence and identify multiplication in all
its actual quotient coordinates. No extra ring instance is introduced.
-/
namespace SchemeMarked
noncomputable section

open PhaseTwo.Multiplicity PhaseTwo.OrbitFieldGradedLocal
open PhaseTwo.Manuscript.Local IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {x : R →ₐ[K] K} {I : Ideal R}

section Coordinates

/-- Mathlib's coordinate ideal for the ring viewed as a module over itself. -/
abbrev stage (I : Ideal R) (n : ℕ) : Ideal R := I ^ n • (⊤ : Ideal R)

theorem stage_eq (I : Ideal R) (n : ℕ) : stage I n = I ^ n := by
  rw [stage, Ideal.smul_eq_mul, Ideal.mul_top]

def coordinate (I : Ideal R) (n : ℕ) (a : AdicCompletion I R) : R ⧸ stage I n := a.val n

private theorem zero_unique (I : Ideal R) (a b : R ⧸ stage I 0) : a = b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact Ideal.Quotient.eq.mpr (by rw [stage_eq, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)

variable (h : RingHom.ker x = I)

/-- The release starts at the residue field, which is mathlib's index one. -/
def stageJet (h : RingHom.ker x = I) (n : ℕ) : (R ⧸ stage I (n+1)) ≃ₐ[K] Jets x n :=
  Ideal.quotientEquivAlgOfEq K (by rw [stage_eq, h])

theorem stageJet_mk (n : ℕ) (r : R) :
    stageJet h n (Ideal.Quotient.mk _ r) = jet x n r := rfl

theorem stageJet_cut {m n : ℕ} (hmn : m ≤ n) (a : R ⧸ stage I (n+1)) :
    cut x hmn (stageJet h n a) =
      stageJet h m (AdicCompletion.transitionMap I R (Nat.succ_le_succ hmn) a) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

def readJets (h : RingHom.ker x = I) : AdicCompletion I R →ₗ[K] completion x where
  toFun a := ⟨fun n => stageJet h n (coordinate I (n+1) a), by
    intro m n hmn
    rw [stageJet_cut]
    exact congrArg (stageJet h m) (a.property (Nat.succ_le_succ hmn))⟩
  map_add' a b := Subtype.ext (funext fun n =>
    map_add (stageJet h n) (coordinate I (n+1) a) (coordinate I (n+1) b))
  map_smul' c a := Subtype.ext (funext fun n =>
    map_smul (stageJet h n) c (coordinate I (n+1) a))

theorem readJets_injective : Function.Injective (readJets h) := by
  intro a b e
  apply AdicCompletion.ext
  rintro (_ | n)
  · exact zero_unique I _ _
  · exact (stageJet h n).injective (congrArg (projectJet x n) e)

theorem readJets_surjective : Function.Surjective (readJets h) := by
  intro a
  let b : ∀ n : ℕ, R ⧸ stage I n
    | 0 => 0
    | n+1 => (stageJet h n).symm (a.val n)
  have hb (n : ℕ) : stageJet h n (b (n+1)) = a.val n :=
    (stageJet h n).apply_symm_apply _
  refine ⟨⟨b, ?_⟩, Subtype.ext (funext hb)⟩
  intro m n hmn
  cases m with
  | zero => exact zero_unique I _ _
  | succ m =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero m hmn).elim
    | succ n =>
      apply (stageJet h m).injective
      rw [← stageJet_cut h (Nat.le_of_succ_le_succ hmn), hb, hb]
      exact a.property _

def adicJets (h : RingHom.ker x = I) : AdicCompletion I R ≃ₗ[K] completion x :=
  LinearEquiv.ofBijective _ ⟨readJets_injective h, readJets_surjective h⟩

theorem adicJets_project (a : AdicCompletion I R) (n : ℕ) :
    projectJet x n (adicJets h a) = stageJet h n (coordinate I (n+1) a) := rfl

theorem adicJets_of (r : R) :
    adicJets h (AdicCompletion.of I R r) = complete x r := rfl

/-- The equivalence preserves and reflects the coordinatewise multiplication
on the module completion, including the redundant quotient at exponent zero. -/
theorem adicJets_mul (a b c : AdicCompletion I R) :
    (∀ n, coordinate I n a * coordinate I n b = coordinate I n c) ↔
      adicJets h a * adicJets h b = adicJets h c := by
  constructor
  · intro he
    apply Subtype.ext
    funext n
    change projectJet x n (adicJets h a * adicJets h b) = projectJet x n (adicJets h c)
    rw [map_mul, adicJets_project, adicJets_project, adicJets_project, ← map_mul, he]
  · intro he n
    cases n with
    | zero => exact zero_unique I _ _
    | succ n =>
      apply (stageJet h n).injective
      rw [map_mul, ← adicJets_project, ← adicJets_project, ← adicJets_project, ← map_mul, he]

end Coordinates

/-- The actual completion at the maximal ideal of the localized ring. -/
def localAdic (x : R →ₐ[K] K) :
    AdicCompletion (maximalIdeal (Stalk x)) (Stalk x) ≃ₗ[K] completion (Germ.eval x) :=
  adicJets (eval_ker x)

theorem localAdic_mul (x : R →ₐ[K] K)
    (a b c : AdicCompletion (maximalIdeal (Stalk x)) (Stalk x)) :
    (∀ n, coordinate _ n a * coordinate _ n b = coordinate _ n c) ↔
      localAdic x a * localAdic x b = localAdic x c :=
  adicJets_mul (eval_ker x) a b c

end
end SchemeMarked

#print axioms SchemeMarked.adicJets
#print axioms SchemeMarked.adicJets_of
#print axioms SchemeMarked.adicJets_mul
#print axioms SchemeMarked.localAdic
#print axioms SchemeMarked.localAdic_mul
