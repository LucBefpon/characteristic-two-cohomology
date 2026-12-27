import PhaseTwo.ManuscriptEarlyKoszulChainZero

/-! # The comparison homotopy and its specialization -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B : Type} [Field K] [CommRing B] {H : ℤ → B → Prop}

namespace Resolution
variable {ε : B →+* K} {P Q : Resolution ε H} {n : ℕ}

structure Compare (P Q : Resolution ε H) (n : ℕ) where
  s : P.freeTerm n →ₗ[B] Q.freeTerm n
  t : Q.freeTerm n →ₗ[B] P.freeTerm n
  h : P.freeTerm n →ₗ[B] P.freeTerm (n+1)
  forward : Carries P Q n s
  backward : Carries Q P n t
  boundary (x) : P.diff n (h (P.diff n x)) = P.diff n x - t (s (P.diff n x))
  homology (x) : x ∈ P.kernel n →
    P.reduced n (reduce ε h x) = x - reduce ε t (reduce ε s x)
  cycles (x) : x ∈ P.kernel n → reduce ε s x ∈ Q.kernel n

variable [Algebra K B] (L : Grading (algebraMap K B) H)

def base (P Q : Resolution ε H) : Compare P Q 0 where
  s := P.startMap Q
  t := Q.startMap P
  h := 0
  forward := start_carries L _ _
  backward := start_carries L _ _
  boundary _ := by rw [LinearMap.zero_apply,map_zero,P.start_cancel,sub_self]
  homology x _ := by
    have hz : reduce ε (0 : P.freeTerm 0 →ₗ[B] P.freeTerm 1) x = 0 := by
      funext i
      simp [reduce,action_apply]
    rw [hz,map_zero,← LinearMap.comp_apply,← reduce_comp,P.start_cancel',reduce_id,
      LinearMap.id_apply,sub_self]
  cycles _ _ := by rw [kernel];trivial

variable (D : Compare P Q n)

def difference (s : P.freeTerm (n+1) →ₗ[B] Q.freeTerm (n+1))
    (t : Q.freeTerm (n+1) →ₗ[B] P.freeTerm (n+1)) :
    P.freeTerm (n+1) →ₗ[B] P.freeTerm (n+1) :=
  LinearMap.id - t.comp s - D.h.comp (P.diff n)

omit [Algebra K B] in
theorem difference_cycle {s : P.freeTerm (n+1) →ₗ[B] Q.freeTerm (n+1)}
    {t : Q.freeTerm (n+1) →ₗ[B] P.freeTerm (n+1)}
    (hs : ∀ x, Q.diff n (s x) = D.s (P.diff n x))
    (ht : ∀ x, P.diff n (t x) = D.t (Q.diff n x)) (x) :
    P.diff n (difference D s t x) = 0 := by
  rw [difference,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,map_sub,map_sub,ht,hs,D.boundary,sub_self]

include L in
theorem extend (D : Compare P Q n) : Nonempty (Compare P Q (n+1)) := by
  obtain ⟨s,hs,he⟩ := D.forward.next L
  obtain ⟨t,ht,he'⟩ := D.backward.next L
  obtain ⟨u,hu⟩ := P.lift_map n _ (difference_cycle D he he')
  refine ⟨⟨s,t,u,hs,ht,?_,?_,?_⟩⟩
  · intro x
    rw [← LinearMap.comp_apply,hu,difference,LinearMap.sub_apply,
      LinearMap.comp_apply,P.complex,map_zero,sub_zero]
    rfl
  · intro x hx
    change P.reduced n x = 0 at hx
    have hh := congrArg (fun p => reduce ε p x) hu
    simp only [difference,reduce_sub,reduce_comp,reduce_id,reduce_diff,
      LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hx,map_zero,sub_zero] at hh
    exact hh
  · intro x hx
    change P.reduced n x = 0 at hx
    change Q.reduced n (reduce ε s x) = 0
    have hh : (Q.diff n).comp s = D.s.comp (P.diff n) := LinearMap.ext he
    rw [← Q.reduce_diff,← LinearMap.comp_apply,← reduce_comp,hh,reduce_comp,LinearMap.comp_apply,
      P.reduce_diff,hx,map_zero]

include L in
theorem compare (P Q : Resolution ε H) (n : ℕ) : Nonempty (Compare P Q n) := by
  induction n with
  | zero => exact ⟨base L _ _⟩
  | succ n ih =>
    obtain ⟨D⟩ := ih
    exact extend L D

end Resolution

end
end PhaseTwo.Manuscript.Koszul
