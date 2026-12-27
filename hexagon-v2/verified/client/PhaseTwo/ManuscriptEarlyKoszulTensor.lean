import PhaseTwo.ManuscriptEarlyKoszulSupport

/-! # Identifying the reduced differential with tensoring by the residue field -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B : Type} [Field K] [CommRing B] {H : ℤ → B → Prop}

namespace Resolution
variable {ε : B →+* K} {P Q : Resolution ε H} {n : ℕ}

open scoped TensorProduct

instance (P : Resolution ε H) (n : ℕ) : AddCommGroup (P.Tor n) := by
  unfold Tor
  infer_instance

instance (P : Resolution ε H) (n : ℕ) : Module K (P.Tor n) := by
  unfold Tor
  infer_instance

def classOf (P : Resolution ε H) (n : ℕ) (x : P.kernel n) : P.Tor n :=
  Submodule.Quotient.mk x

theorem class_zero (P : Resolution ε H) (n : ℕ) (x : P.kernel n) :
    P.classOf n x = 0 ↔ x.val ∈ LinearMap.range (P.reduced n) :=
  Submodule.Quotient.mk_eq_zero _

theorem support_iff (P : Resolution ε H) (n : ℕ) (p : ℤ) :
    P.Supported n p ↔
    ∃ x : P.kernel n, (∀ i, x.val i ≠ 0 → (P.term n).wt i = p) ∧ P.classOf n x ≠ 0 := by
  constructor
  · rintro ⟨x,hx,hp,hn⟩
    exact ⟨⟨x,hx⟩,hp,mt (P.class_zero n _).mp hn⟩
  · rintro ⟨x,hp,hn⟩
    exact ⟨x.val,x.property,hp,mt (P.class_zero n x).mpr hn⟩

variable [Algebra B K]

def tensorRows (B K J : Type) [CommRing B] [Field K] [Algebra B K] [Fintype J] :
    K ⊗[B] (J → B) ≃ₗ[K] (J → K) :=
  ((Pi.basisFun B J).baseChange K).equivFun

theorem tensorRows_pure {J : Type} [Fintype J] (c : K) (x : J → B) :
    tensorRows B K J (c ⊗ₜ[B] x) = c • (algebraMap B K ∘ x) := by
  funext i
  rw [tensorRows,Module.Basis.equivFun_apply,Module.Basis.baseChange_repr_tmul,
    Pi.basisFun_repr,Algebra.smul_def,Pi.smul_apply,Function.comp_apply,smul_eq_mul,mul_comm]

/-- Here the algebra structure on the field is the augmentation. -/
theorem tensor_differential (P : Resolution (algebraMap B K) H) (n : ℕ)
    (x : K ⊗[B] P.freeTerm (n+1)) :
    tensorRows B K _ ((P.diff n).baseChange K x) =
      P.reduced n (tensorRows B K _ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul,tensorRows_pure,tensorRows_pure,map_smul,P.reduced_eval]

end Resolution

end
end PhaseTwo.Manuscript.Koszul
