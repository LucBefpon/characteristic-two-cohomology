import SpinDiagonalMap

/-!
# Every diagonal norm-one normalizer belongs to the displayed torus
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open Clifford
variable {i j : Fin n} {b c : Bool}

variable {k l : Fin n}

theorem phi_flip (v : Space n alt R) (x : Bits n) (hi : x i = false) :
    phi v x (flip i x) = v (.inl (e i)) := by
  have hn : x ≠ flip i x := by
    intro he
    have h := congrFun he i
    simp [hi] at h
  simp only [phi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.add_apply,Matrix.sum_apply,
    Matrix.smul_apply,Matrix.one_apply,ite_eq_right hn,smul_zero,add_zero]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [term,gamma,hi]
  intro j _ hj
  have hu : flip j x ≠ flip i x := by
    intro he
    have h := congrFun he i
    simp [flip_away hj.symm,hi] at h
  simp [term,gamma,hu]

theorem diag_ratio {d : Bits n → R} {g : End n alt R}
    (h : Realizes (Matrix.diagonal d) g) (x : Bits n) (hi : x i = false) :
    d x = (g.mulVec (E R alt i)) (.inl (e i)) * d (flip i x) := by
  have e := congrArg (fun M : Mat n R => M x (flip i x)) (h.acts (E R alt i))
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,phi_flip _ _ hi,phi_flip _ _ hi,E,
    Pi.single_eq_same,mul_one] at e
  exact e

theorem from_top (v : Bits n → Rˣ) (a : Fin n → Rˣ)
    (ha : ∀ i x, x i = false → v x = a i * v (flip i x)) (x : Bits n) :
    v x = v (allOnes n) * ∏ i, if x i then 1 else a i := by
  let part (s : Finset (Fin n)) : Bits n := fun i => if i ∈ s then x i else true
  have e (s : Finset (Fin n)) :
      v (part s) = v (allOnes n) * ∏ i ∈ s, if x i then 1 else a i := by
    induction s using Finset.induction_on with
    | empty => simp [part]; rfl
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have ht : part (insert i s) i = x i := by simp [part]
      have hs (j : Fin n) (hj : j ≠ i) : part (insert i s) j = part s j := by simp [part,hj]
      cases he : x i
      · have hf : flip i (part (insert i s)) = part s := by
          funext j
          by_cases hj : j = i
          · subst j; rw [flip_here,ht,he]; simp [part,hi]
          rw [flip_away hj,hs j hj]
        rw [ha i _ (ht.trans he),hf,ih]
        simp only [Bool.false_eq_true,ite_false]
        ac_rfl
      have hf : part (insert i s) = part s := by
        funext j
        by_cases hj : j = i
        · subst j; rw [ht,he]; simp [part,hi]
        exact hs _ hj
      rw [hf,ih];simp
  simpa [part] using e Finset.univ

theorem diagonal_parameters (k : Fin n) {d : Bits n → R} {g : End n alt R}
    (h : Realizes (Matrix.diagonal d) g) :
    ∃ t : Fin n → Rˣ, ∀ x, d x = (weight k t x).val := by
  have hh (x : Bits n) : d x * d (complement n x) = 1 := by
    have h' := congrArg (fun M : Mat n R => M x x) h.right
    rwa [Matrix.diagonal_mul,rev_apply,Matrix.diagonal_apply_eq,Matrix.one_apply_eq] at h'
  let v (x : Bits n) : Rˣ := ⟨d x,d (complement n x),hh x,(mul_comm _ _).trans (hh x)⟩
  let o := allOnes n
  let a (i : Fin n) := v (flip i o) * (v o)⁻¹
  have hu (i : Fin n) : (a i).val = (g.mulVec (E R alt i)) (.inl (e i)) := by
    change d (flip i o) * d (complement n o) = _
    rw [diag_ratio h (flip i o) (i := i) (by rw [flip_here];rfl),
      Clifford.flip_flip,mul_assoc,hh,mul_one]
  have ha (i : Fin n) (x : Bits n) (hi : x i = false) : v x = a i * v (flip i x) := by
    apply Units.ext
    rw [Units.val_mul,hu]
    exact diag_ratio h x hi
  let t : Fin n → Rˣ := fun i => if i = k then v o else a i
  have he (x : Bits n) (hk : x k = true) :
      v x = t k * ∏ i, if x i then 1 else t i := by
    rw [from_top v a ha x,show t k = v o by simp [t]]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases e : i = k
    · simp [e,hk]
    simp [t,e]
  refine ⟨t,fun x => ?_⟩
  change (v x).val = _
  cases hk : x k
  · have hv : v x = (v (complement n x))⁻¹ := Units.ext (congrArg d
      (show x = complement n (complement n x) from funext fun _ => (Bool.not_not _).symm))
    rw [hv,he _ (by simp [complement,hk])]
    simp [weight,hk,complement]
    apply Finset.prod_congr rfl
    intro i _
    cases x i <;> rfl
  rw [he x hk,weight,ite_eq_left hk]

#print axioms diagonal_parameters

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
