import PhaseTwo.ManuscriptLateSmallRank

/-! # Corollary 12.4, the primitive alternating scheme inside the Spin₅ cone -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}

theorem p₅_map (Z : M 2 R) (φ : R →+* S) :
    (p₅ Z).map φ = p₅ (Z.map φ) := by
  ext i j
  change Fin 4 at i j
  fin_cases i <;> fin_cases j <;> simp [p₅,body,primitive]

theorem primitive_iff [CharP R 2] (Z : M 2 R) (hs : Z.transpose = Z) :
    p₅ Z = 0 ↔ Pf.Alternating Z ∧ Pf.scalar Z 1 = 0 := by
  constructor
  · intro hz
    have h (i j) : p₅ Z i j = 0 := congrArg (fun m : M 2 R => m i j) hz
    have ha : Pf.Alternating Z := by
      refine ⟨fun i j => congrArg (fun m => m j i) hs,?_⟩
      intro i
      change Fin 4 at i
      fin_cases i
      · exact h 0 2
      · exact h 1 3
      · exact h 0 3
      · exact h 1 2
    refine ⟨ha,?_⟩
    rw [Pf.first ha,Fin.sum_univ_two]
    exact h 0 1
  rintro ⟨ha,h₁⟩
  rw [Pf.first ha,Fin.sum_univ_two] at h₁
  change Z 0 1 + Z 2 3 = 0 at h₁
  rw [p₅,h₁,ha.diag,ha.diag,ha.diag,ha.diag]
  ext i j
  change Fin 4 at i j
  fin_cases i <;> fin_cases j <;> rfl

theorem primitive_cuts (K : Type) [Field K] [CharP K 2] [CharP R 2] [Algebra K R]
    (Z : M 2 R) (hs : Z.transpose = Z) (hz : Z * sympJ _ 2 * Z = 0) (hp : p₅ Z = 0) :
    Pf.Cuts 2 true Z 0 := by
  obtain ⟨ha,he⟩ := (primitive_iff _ hs).mp hp
  have h : Pf.MatrixRelations Z 0 := by
    refine ⟨ha,Matrix.mulVec_zero _,hz,?_⟩
    intro j hj hk
    rcases show j = 1 ∨ j = 2 by omega with rfl|rfl
    · exact he
    have hl : Ideal.span {x : R | ∃ j, 1 ≤ j ∧ j < 2 ∧ x = Pf.scalar Z j} ≤ ⊥ := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,hi,hj,rfl⟩
      rw [show i = 1 by omega,he]
      exact Ideal.zero_mem _
    exact hl (Pf.cutoff K ha hz 2 (by decide) (by decide))
  exact ⟨h,h.long,fun _ => rfl⟩

attribute [local instance] Sp.finite
variable (K) [CharP K 2] [Algebra K R]

theorem Z_exists (Z : M n R) (hs : Z.transpose = Z) (hz : Z * sympJ _ n * Z = 0) :
    ∃ q : (Sp.group K n).Cone →ₐ[K] R, (Sp.coneZ K n).map q = Z := by
  have hl : Minors.rankIdeal K n n ≤ RingHom.ker (evalMatrix (K := K) Z) := by
    rw [Minors.redundant,Symplectic.symmetric_test,Symplectic.standard_form,Symplectic.value,
      variableMatrix_eval]
    exact ⟨hs,hz⟩
  let p := Ideal.Quotient.liftₐ _ (evalMatrix (K := K) Z) (fun _ h => hl h)
  let q := p.comp (Sp.coneIso K n).symm.toAlgHom
  refine ⟨q,?_⟩
  have hp : (Pf.ordinary K n n).map p = Z := Matrix.ext fun i j =>
    evalMatrix_X (K := K) Z i j
  rw [← Sp.coneIso_map]
  ext i j
  change p ((Sp.coneIso K n).symm (Sp.coneIso K n (Pf.ordinary K n n i j))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact congrArg (fun m : M n R => m i j) hp

end
end PhaseTwo.ManuscriptLate.Small
