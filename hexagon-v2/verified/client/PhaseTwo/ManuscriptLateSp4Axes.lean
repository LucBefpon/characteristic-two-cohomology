import PhaseTwo.ManuscriptLateSp4Ranks

/-! # Example 12.3, ideals of the two closures

Each coordinate axis is a retract of the full presentation. Its ideal is
prime and agrees with the ideal of functions vanishing on the corresponding
nonzero matrix locus. The sum of the ideals is the ideal of the origin.
-/

namespace PhaseTwo.ManuscriptLate.SpFour
noncomputable section
open CharTwo CharTwo.Sp4 CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 750000

variable (K : Type) [Field K]

def vAxis : Ideal (B' K) :=
  Ideal.span (Set.range fun e : Fin 4 × Fin 4 => pB K e.1 e.2)

def pAxis : Ideal (B' K) := Ideal.span (Set.range (vB K))

private theorem p_mem (i j : Fin 4) : pB K i j ∈ vAxis K :=
  Ideal.subset_span ⟨(i,j),rfl⟩

private theorem v_mem (i : Fin 4) : vB K i ∈ pAxis K :=
  Ideal.subset_span ⟨i,rfl⟩

private def keepV : B' K →ₐ[K] B' K :=
  liftB' K (vB K) (fun _ _ => 0) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

private def keepP : B' K →ₐ[K] B' K :=
  liftB' K (fun _ => 0) (pB K) (pB_01_add_23 K) (by simp) (by simp) (by simp) (by simp)
    (B'_quartic K)

private theorem keepV_v (i : Fin 4) : keepV K (vB K i) = vB K i :=
  liftB'_vB K _ _ _ _ _ _ _ _ i

private theorem keepP_v (i : Fin 4) : keepP K (vB K i) = 0 :=
  liftB'_vB K _ _ _ _ _ _ _ _ i

private theorem keepV_p (i j : Fin 4) : keepV K (pB K i j) = 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact liftB'_pB K _ _ _ _ _ _ _ _ h
  · rw [pB_diag,map_zero]
  rw [pB_symm]
  exact liftB'_pB K _ _ _ _ _ _ _ _ h

private theorem keepP_p (i j : Fin 4) : keepP K (pB K i j) = pB K i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact liftB'_pB K _ _ _ _ _ _ _ _ h
  · rw [pB_diag,map_zero]
  rw [pB_symm]
  exact liftB'_pB K _ _ _ _ _ _ _ _ h

private theorem kernel_le {R : Type} [CommRing R] [Algebra K R]
    (I : Ideal (B' K)) (f : B' K →ₐ[K] R) (g : R →ₐ[K] (B' K ⧸ I))
    (e : g.comp f = Ideal.Quotient.mkₐ K I) : RingHom.ker f ≤ I := by
  intro a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ K I a = 0
  rw [← e,AlgHom.comp_apply,show f a = 0 from ha,map_zero]

private theorem vAxis_eq : vAxis K = RingHom.ker (keepV K) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact keepV_p K i j
  apply kernel_le K _ _ (Ideal.Quotient.mkₐ K _)
  refine B'_hom_ext K (R := B' K ⧸ vAxis K) ?_ ?_
  · intro i
    rw [AlgHom.comp_apply,keepV_v]
  intro i j _
  rw [AlgHom.comp_apply,keepV_p,map_zero]
  exact (Ideal.Quotient.eq_zero_iff_mem.mpr (p_mem K i j)).symm

private theorem pAxis_eq : pAxis K = RingHom.ker (keepP K) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact keepP_v K i
  apply kernel_le K _ _ (Ideal.Quotient.mkₐ K _)
  refine B'_hom_ext K (R := B' K ⧸ pAxis K) ?_ ?_
  · intro i
    rw [AlgHom.comp_apply,keepP_v,map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (v_mem K i)).symm
  intro i j _
  rw [AlgHom.comp_apply,keepP_p]

variable [CharP K 2]

theorem axes_prime : (vAxis K).IsPrime ∧ (pAxis K).IsPrime := by
  let := domain K
  let : IsDomain (B' K) := Function.Injective.isDomain (orbMap K) (orbMap_injective K)
  rw [vAxis_eq,pAxis_eq]
  exact ⟨RingHom.ker_isPrime _,RingHom.ker_isPrime _⟩

private theorem vAxis_at (x : Point K) :
    vAxis K ≤ RingHom.ker (value x) ↔ (matrix x).rank ≤ 1 := by
  rw [rank_axis]
  refine ⟨fun h i j => h (p_mem K i j),fun h => Ideal.span_le.mpr ?_⟩
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact h i j

private theorem pAxis_at (x : Point K) :
    pAxis K ≤ RingHom.ker (value x) ↔ Alternating x := by
  rw [alternating_axis]
  refine ⟨fun h i => h (v_mem K i),fun h => Ideal.span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  exact h i

def origin : Point K := ⟨0,(group K).local_rsq_zero⟩

/-- The two axes intersect scheme-theoretically in the reduced origin. -/
theorem axes_intersection : vAxis K ⊔ pAxis K = RingHom.ker (value (origin K)) := by
  have h := (axes_meet (origin K)).mpr rfl
  have hv := (vAxis_at K _).mpr h.1
  have hp := (pAxis_at K _).mpr h.2
  apply le_antisymm (sup_le hv hp)
  apply kernel_le K _ _ (Algebra.ofId K _)
  refine B'_hom_ext K (R := B' K ⧸ (vAxis K ⊔ pAxis K)) ?_ ?_
  · intro i
    rw [AlgHom.comp_apply,show value (origin K) (vB K i) = 0 from hp (v_mem K i),map_zero]
    have le : pAxis K ≤ vAxis K ⊔ pAxis K := le_sup_right
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (le (v_mem K i))).symm
  intro i j _
  rw [AlgHom.comp_apply,show value (origin K) (pB K i j) = 0 from hv (p_mem K i j),map_zero]
  have le : vAxis K ≤ vAxis K ⊔ pAxis K := le_sup_left
  exact (Ideal.Quotient.eq_zero_iff_mem.mpr (le (p_mem K i j))).symm

private theorem rank_pos (x : Point K) (hx : x.val ≠ 0) : 0 < (matrix x).rank := by
  rw [Matrix.rank_eq_finrank_span_cols]
  by_contra! h
  have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  apply hx
  apply (lieSymEquiv K).injective
  rw [map_zero]
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have hj : (matrix x).col j ∈ Submodule.span K (Set.range (matrix x).col) :=
    Submodule.subset_span (Set.mem_range_self j)
  rw [hbot,Submodule.mem_bot] at hj
  exact congrFun hj i

private theorem rank_bound (x : Point K) : (matrix x).rank ≤ 2 := by
  let M := (lieEquiv K x.val).val
  have hm : M * M = 0 := by
    rw [show M = _ from rfl,← lie_rsq,x.property,map_zero]
    rfl
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    rintro v ⟨u,rfl⟩
    rw [LinearMap.mem_ker]
    change M.mulVec (M.mulVec u) = 0
    rw [Matrix.mulVec_mulVec,hm,Matrix.zero_mulVec]
  have hmono := Submodule.finrank_mono hle
  have hr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at hr
  change (M * J K).rank ≤ 2
  apply (Matrix.rank_mul_le_left _ _).trans
  rw [Matrix.rank]
  omega

variable [IsAlgClosed K]

private theorem closure (I : Ideal (B' K)) (hi : I.IsPrime) (b : B' K)
    (hb : b ∉ I) (hz : value (origin K) b = 0) (a : B' K) :
    a ∈ I ↔ ∀ x : Point K, I ≤ RingHom.ker (value x) → x.val ≠ 0 → value x a = 0 := by
  refine ⟨fun ha _ h _ => h ha,fun h => ?_⟩
  let : Algebra.FiniteType K (B' K) := Algebra.FiniteType.of_surjective _ (present_surjective K)
  suffices a*b ∈ I.radical from (hi.mem_or_mem (hi.isRadical this)).resolve_right hb
  apply (Vertex.vanishes_iff_radical K I _).mp
  intro f hf
  obtain ⟨x,rfl⟩ := value_surjective f
  rw [map_mul]
  by_cases hx : x.val = 0
  · rw [show x = origin K from Subtype.ext hx,hz,mul_zero]
  rw [h x hf hx,zero_mul]

/-- Setting p to zero gives exactly the ideal of the rank-one closure. -/
theorem rank_one_closure (a : B' K) :
    a ∈ vAxis K ↔ ∀ x : Point K, (matrix x).rank = 1 → value x a = 0 := by
  have hne : vB K 0 ∉ vAxis K := by
    rw [vAxis_eq,RingHom.mem_ker,keepV_v]
    intro he
    apply generators_minimal K 0
    change vB K 0 ∈ _
    rw [he]
    exact zero_mem _
  have hz := (alternating_axis _).mp ((axes_meet (origin K)).mpr rfl).2 0
  refine ⟨fun ha x hr => (vAxis_at K x).mpr hr.le ha,fun h => ?_⟩
  apply (closure K _ (axes_prime K).1 _ hne hz a).mpr
  intro x hi hx
  exact h x (le_antisymm ((vAxis_at K x).mp hi) (rank_pos K x hx))

/-- Setting v to zero gives exactly the ideal of the alternating rank-two closure. -/
theorem alternating_closure (a : B' K) :
    a ∈ pAxis K ↔ ∀ x : Point K, Alternating x → (matrix x).rank = 2 → value x a = 0 := by
  have hne : pB K 0 2 ∉ pAxis K := by
    rw [pAxis_eq,RingHom.mem_ker,keepP_p]
    intro he
    apply generators_minimal K 5
    change pB K 0 2 ∈ _
    rw [he]
    exact zero_mem _
  have hz := (rank_axis _).mp ((axes_meet (origin K)).mpr rfl).1 0 2
  refine ⟨fun ha x ht _ => (pAxis_at K x).mpr ht ha,fun h => ?_⟩
  apply (closure K _ (axes_prime K).2 _ hne hz a).mpr
  intro x hi hx
  have ht := (pAxis_at K x).mp hi
  have hn : ¬ (matrix x).rank ≤ 1 := fun hr => hx ((axes_meet x).mp ⟨hr,ht⟩)
  exact h x ht (le_antisymm (rank_bound K x) (by omega))

end
end PhaseTwo.ManuscriptLate.SpFour
