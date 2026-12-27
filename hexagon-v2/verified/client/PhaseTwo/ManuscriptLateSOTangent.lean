import PhaseTwo.ManuscriptLateSOLinear
import CharTwo.VertexMatrixConeJets

/-! # Corollary 12.4, dual-number points of the orthogonal Lie algebra

Use isometries fixing the polar radical, based at the identity over
K[ε]/(ε²). In even dimension the identity belongs to the special
component and the radical is zero. In odd dimension the last basis
vector spans the radical and is fixed.
-/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open CharTwo.AffineGroup.DualTest CharTwo.Symbol.Jets

structure Preserves (g : End n alt R) : Prop where
  fixed : ∀ i t, g i (.inr t) = (1 : End n alt R) i (.inr t)
  norm : ∀ x, form (g.mulVec x) = form x

def Lie (T : End n alt K) := Preserves (identityPlus T)

theorem operator_map (alt : Bool) (P : Mat n R) (v : Vec n R) (φ : R →+* S) :
    (operator alt P v).map φ = operator alt (P.map φ) (fun i => φ (v i)) := by
  have he : (stack alt P v).map φ = stack alt (P.map φ) (fun i => φ (v i)) := by
    ext i j
    cases i <;> rfl
  have hd : (restrict n alt R).map φ = restrict n alt S := by
    ext i j
    cases j with
    | inl j => exact congrArg (fun m => m i j) (Sp.transport φ n)
    | inr => exact map_zero φ
  rw [operator,Matrix.map_mul,he,hd]
  rfl

variable [CharP K 2]

theorem linear_map {T : End n alt K} (h : LinearTest T) [CharP R 2] (φ : K →+* R) :
    LinearTest (T.map φ) := by
  obtain ⟨P,v,ha,hv,rfl⟩ := (linear_iff T).mp h
  refine (linear_iff _).mpr ⟨_,_,ha.map φ,?_,(operator_map _ _ _ _).symm⟩
  intro ht
  funext i
  rw [hv ht,Pi.zero_apply,map_zero,Pi.zero_apply]

omit [CharP K 2] in
theorem epsilon_test (a : K) :
    epsilon K * algebraMap K (Trunc K 2) a = 0 → a = 0 := by
  intro h
  have he : cut K 2 (Polynomial.X * Polynomial.C a) = 0 := by
    rw [map_mul]
    exact h
  have hs := congrArg (slope K K) he
  rwa [slope_cut,Polynomial.coeff_X_mul,Polynomial.coeff_C_zero,map_zero] at hs

theorem lie_test (T : End n alt K) : Lie T ↔ LinearTest T := by
  let B := Trunc K 2
  have : Nontrivial B := (CharTwo.AffineGroup.DualTest.origin K K).toRingHom.domain_nontrivial
  let f := algebraMap K B
  let := charP_of_injective_algebraMap f.injective 2
  have he : epsilon K ^ 2 = 0 := (pow_two _).trans (epsilon_square K)
  have eq (x : Space n alt B) :
      form ((identityPlus T).mulVec x) =
        form x + epsilon K * polar (x ∘ Sum.inl) ((T.map f).mulVec x ∘ Sum.inl) := by
    rw [identityPlus,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,varied,he,
      zero_mul,add_zero]
  constructor
  · intro h
    constructor
    · intro i t
      apply epsilon_test
      exact add_left_cancel ((h.fixed i t).trans (add_zero _).symm)
    intro x
    have hp := h.norm (fun i => f (x i))
    rw [eq] at hp
    have hh := add_left_cancel (hp.trans (add_zero _).symm)
    apply epsilon_test
    have hx :
        f (polar (x ∘ Sum.inl) (T.mulVec x ∘ Sum.inl)) =
        polar ((fun i => f (x i)) ∘ Sum.inl)
          ((T.map f).mulVec (fun i => f (x i)) ∘ Sum.inl) := by
      simp [polar_eq,Matrix.mulVec,dotProduct,map_sum]
    rw [show algebraMap K B = f from rfl,hx]
    exact hh
  intro h
  have hm := linear_map h f
  refine ⟨fun i t => ?_,fun x => ?_⟩
  · rw [identityPlus,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,h.1,map_zero,smul_zero,
      add_zero]
  rw [eq,hm.2,mul_zero,add_zero]

theorem lie_coordinates (T : End n alt K) :
    Lie T ↔ ∃ (P : Mat n K) (v : Vec n K), Alternating P ∧
      (alt = true → v = 0) ∧ operator alt P v = T :=
  (lie_test T).trans (linear_iff T)

end
end PhaseTwo.ManuscriptLate.SO
