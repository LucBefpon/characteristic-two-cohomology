import PhaseTwo.ManuscriptEarlyKoszulChainMap

/-! # Comparison in degree zero -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B : Type} [Field K] [CommRing B] {H : ℤ → B → Prop}

namespace Resolution
variable {ε : B →+* K} {P Q : Resolution ε H} {n : ℕ}

def startMap (P Q : Resolution ε H) : P.freeTerm 0 →ₗ[B] Q.freeTerm 0 :=
  LinearMap.pi fun _ => (LinearMap.proj P.start.default : P.freeTerm 0 →ₗ[B] B)

variable [Algebra K B] (L : Grading (algebraMap K B) H)

include L in
theorem start_carries (P Q : Resolution ε H) : Carries P Q 0 (P.startMap Q) := by
  constructor
  · intro i j
    change H ((P.term 0).wt i-(Q.term 0).wt j)
      ((Pi.single i 1 : (P.term 0).idx → B) P.start.default)
    rw [P.weight,Q.weight,sub_self,P.start.uniq i,Pi.single_eq_same]
    simpa only [map_one] using L.scalar 1
  · intro x
    apply (Q.exact_zero _).mp
    exact fun _ => P.augmented _ _

omit [Algebra K B] in
theorem start_cancel (P Q : Resolution ε H) (x) :
    Q.startMap P (P.startMap Q x) = x := by
  funext i
  change x P.start.default = x i
  rw [P.start.uniq i]

omit [Algebra K B] in
theorem start_cancel' (P Q : Resolution ε H) :
    (Q.startMap P).comp (P.startMap Q) = LinearMap.id :=
  LinearMap.ext (P.start_cancel Q)

omit [Algebra K B] in
theorem reduce_diff (P : Resolution ε H) (n : ℕ) :
    reduce ε (P.diff n) = P.reduced n := reduce_action ε _

omit [Algebra K B] in
/-- Lifting a map from a free module into a kernel. -/
theorem lift_map (P : Resolution ε H) (n : ℕ)
    (L : P.freeTerm (n+1) →ₗ[B] P.freeTerm (n+1))
    (h : ∀ x, P.diff n (L x) = 0) :
    ∃ u : P.freeTerm (n+1) →ₗ[B] P.freeTerm (n+2), (P.diff (n+1)).comp u = L := by
  choose y hy using fun i => (P.exact_succ n _).mp (h (Pi.single i 1))
  refine ⟨action y B,LinearMap.ext (fun x => ?_)⟩
  rw [LinearMap.comp_apply,diff,action_comp]
  simp only [hy]
  exact action_vec L x

end Resolution

end
end PhaseTwo.Manuscript.Koszul
