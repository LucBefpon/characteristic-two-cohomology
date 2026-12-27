import CharTwo.SymbolSLInversion

/-!
# Computing all Tate classes by a quadratic relation

The trace and both off-diagonal coordinates belong to the subalgebra
of invariants whose classes come from k[b,c]. Every function is linear
in the first diagonal entry over this subalgebra. Invariance forces
the linear coefficient to vanish.
-/

namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open Frontier.Tate Symbol MvPolynomial
variable (K : Type) [Field K] [CharP K 2]

/-- The invariant functions whose Tate class already comes from k[b,c]. -/
def tracked : Subalgebra K (Coord K) :=
  ((tateMap K).range.comap (clsAlg K (group K).σ.toRingHom)).map
    (Inversion.fixedIncl (group K).σ)

theorem mem_tracked {x : Coord K} :
    x ∈ tracked K ↔ ∃ z : Fixed K, (∃ p, tateMap K p = cls (group K).σ.toRingHom z) ∧
      z.val = x := Iff.rfl

theorem tracked_fixed {x : Coord K} (hx : x ∈ tracked K) : (group K).σ x = x := by
  obtain ⟨z,_,rfl⟩ := (mem_tracked K).mp hx
  exact fixedRing_eq z

theorem off_tracked (i : Fin 2) : off K i ∈ tracked K :=
  (mem_tracked K).mpr ⟨fixedPoly K (X i),⟨X i,rfl⟩,bc_X K i⟩

theorem t_tracked : t K ∈ tracked K := by
  have ht : (group K).σ (t K) = t K := by rw [t,map_add,σ_a,σ_e,add_comm]
  refine (mem_tracked K).mpr ⟨⟨t K,ht⟩,⟨0,?_⟩,rfl⟩
  rw [map_zero,eq_comm,cls_eq_zero_iff]
  exact ⟨a K,trace_transfer K⟩

def quadratic : Subalgebra K (Coord K) where
  carrier := {x | ∃ p ∈ tracked K, ∃ q ∈ tracked K, x = p + a K * q}
  zero_mem' := ⟨0,(tracked K).zero_mem,0,(tracked K).zero_mem,by simp⟩
  one_mem' := ⟨1,(tracked K).one_mem,0,(tracked K).zero_mem,by simp⟩
  algebraMap_mem' x :=
    ⟨_,(tracked K).algebraMap_mem x,0,(tracked K).zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨p,hp,q,hq,rfl⟩ ⟨r,hr,s,hs,rfl⟩
    exact ⟨p+r,add_mem hp hr,q+s,add_mem hq hs,by ring⟩
  mul_mem' := by
    rintro _ _ ⟨p,hp,q,hq,rfl⟩ ⟨r,hr,s,hs,rfl⟩
    have hb : b K ∈ tracked K := off_tracked K 0
    have hc : c K ∈ tracked K := off_tracked K 1
    refine ⟨p*r+(1+b K*c K)*(q*s),
      add_mem (mul_mem hp hr) (mul_mem (add_mem (tracked K).one_mem (mul_mem hb hc))
        (mul_mem hq hs)),p*s+q*r+t K*(q*s),
      add_mem (add_mem (mul_mem hp hs) (mul_mem hq hr)) (mul_mem (t_tracked K) (mul_mem hq hs)),?_⟩
    calc
      _ = p*r+a K*(p*s+q*r)+(a K*a K)*(q*s) := by ring
      _ = _ := by rw [a_square]; ring

theorem quadratic_all (x : Coord K) : x ∈ quadratic K := by
  have inc (z : Coord K) (hz : z ∈ tracked K) : z ∈ quadratic K :=
    ⟨z,hz,0,(tracked K).zero_mem,by simp⟩
  have ha : a K ∈ quadratic K :=
    ⟨0,(tracked K).zero_mem,1,(tracked K).one_mem,by simp⟩
  have he : e K ∈ quadratic K := by
    simpa only [t,add_sub_cancel_left] using (quadratic K).sub_mem (inc _ (t_tracked K)) ha
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K) x
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [C_eq_algebraMap,AlgHom.commutes]
    exact (quadratic K).algebraMap_mem _
  | add p q hp hq => rw [map_add];exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    apply mul_mem hp
    rcases i with ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · exact ha
    · exact inc _ (off_tracked K 0)
    · exact inc _ (off_tracked K 1)
    · exact he

theorem fixed_tracked (z : Fixed K) : z.val ∈ tracked K := by
  let := domain K
  obtain ⟨p,hp,q,hq,he⟩ := quadratic_all K z.val
  have hz : (group K).σ z.val = z.val := fixedRing_eq z
  rw [he,map_add,map_mul,tracked_fixed K hp,tracked_fixed K hq,σ_a] at hz
  have hq0 : t K * q = 0 := by
    rw [t,add_mul,add_left_cancel hz,twice K]
  have hq' := (mul_eq_zero.mp hq0).resolve_left (trace_ne_zero K)
  rwa [he,hq',mul_zero,add_zero]

theorem tateMap_surjective : Function.Surjective (tateMap K) := by
  intro x
  obtain ⟨z,rfl⟩ := cls_surjective _ x
  obtain ⟨w,hw,he⟩ := (mem_tracked K).mp (fixed_tracked K z)
  rwa [← show w = z from Subtype.ext he]

end
end CharTwo.SL2
