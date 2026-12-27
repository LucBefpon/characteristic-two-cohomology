import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Parity from residue fields in the support

For a finite-dimensional module, it suffices to test residue degrees
at the maximal ideals containing the annihilator of some element.
A simple quotient supplies such a residue field. No ramification
formula is needed.
-/
namespace PhaseTwo.Parity
noncomputable section
open Module
set_option autoImplicit false

variable {F B : Type} [Field F] [CommRing B] [Algebra F B]

/-- All closed points in the support of M have even residue degree. -/
def EvenSupport (F B M : Type) [Field F] [CommRing B] [Algebra F B]
    [AddCommGroup M] [Module B M] : Prop :=
  ∀ (P : Ideal B) [P.IsMaximal] [Module.Finite F (B ⧸ P)] (x : M),
    (∀ b : B, b • x = 0 → b ∈ P) → Even (finrank F (B ⧸ P))

theorem even_dimension (F B : Type) [Field F] [CommRing B] [Algebra F B] (n : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module F M] [Module B M] [IsScalarTower F B M]
      [Module.Finite F M], finrank F M < n → EvenSupport F B M → Even (finrank F M) := by
  induction n with
  | zero => intro M _ _ _ _ _ h; omega
  | succ n ih =>
    intro M _ _ _ _ _ h he
    by_cases hz : finrank F M = 0
    · rw [hz]; exact ⟨0,rfl⟩
    let : Nontrivial M := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hz)
    let : IsNoetherian B M := isNoetherian_of_tower F inferInstance
    obtain ⟨N,hN,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule B M)).resolve_left bot_ne_top
    let Q := M ⧸ N
    let : IsSimpleModule B Q := isSimpleModule_iff_isCoatom.mpr hN
    let : Nontrivial Q := IsSimpleModule.nontrivial B Q
    let : Module.Finite F Q := Module.Finite.of_surjective (N.mkQ.restrictScalars F)
      N.mkQ_surjective
    let : Module.Finite F N := Module.Finite.of_injective (N.subtype.restrictScalars F)
      Subtype.val_injective
    have hdim : finrank F Q + finrank F N = finrank F M :=
      (N.restrictScalars F).finrank_quotient_add_finrank
    have hn : 0 < finrank F Q := Module.finrank_pos
    have h₁ : Even (finrank F N) := by
      apply ih N (by omega)
      intro P hP hf x hx
      exact he P x.val (fun b hb => hx b (Subtype.ext hb))
    obtain ⟨y,hy⟩ := exists_ne (0 : Q)
    obtain ⟨x,hx⟩ := N.mkQ_surjective y
    let l := LinearMap.toSpanSingleton B Q y
    let P : Ideal B := l.ker
    let : P.IsMaximal := IsSimpleModule.ker_toSpanSingleton_isMaximal B hy
    let e : (B ⧸ P) ≃ₗ[F] Q :=
      (l.quotKerEquivOfSurjective (IsSimpleModule.toSpanSingleton_surjective B hy)).restrictScalars F
    let : Module.Finite F (B ⧸ P) := Module.Finite.of_injective e.toLinearMap e.injective
    have h₂ : Even (finrank F (B ⧸ P)) := by
      apply he P x
      intro b hb
      change b • y = 0
      rw [← hx,← map_smul,hb,map_zero]
    rw [e.finrank_eq] at h₂
    rw [← hdim]
    exact h₂.add h₁

theorem EvenSupport.even {M : Type} [AddCommGroup M] [Module F M] [Module B M]
    [IsScalarTower F B M] [Module.Finite F M] (h : EvenSupport F B M) : Even (finrank F M) :=
  even_dimension F B _ M (Nat.lt_succ_self _) h

end
end PhaseTwo.Parity
