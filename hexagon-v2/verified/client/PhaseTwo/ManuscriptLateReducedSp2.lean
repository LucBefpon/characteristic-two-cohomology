import CharTwo.ExampleGL2Cone

/-! # Theorem 12.6 in symplectic rank one

For the original two ideals of the special linear group in dimension two,
we prove reducedness before taking a radical. Restriction from the known
GL₂ radical removes the possible nilpotents on the Lie side. Translation
by the identity gives the group calculation on the universal points.
-/

namespace PhaseTwo.ManuscriptLate.SpTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.SL2
set_option autoImplicit false
set_option maxHeartbeats 950000

variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] GL2.finite_type

abbrev N := (group K).Cone
abbrev res := (group K).polyD.restrict
abbrev B := Coord K ⧸ Inversion.equations (group K).σ
abbrev π := Ideal.Quotient.mkₐ K (Inversion.equations (group K).σ)

/-- The quadratic relation suffices over arbitrary test algebras. -/
theorem factors {R : Type} [CommRing R] [Algebra K R] (f : (group K).Q →ₐ[K] R)
    (hf : f (h K)^2 + f (u K) * f (v K) = 0) :
    (group K).polyD.equations.radical ≤ RingHom.ker f := by
  let s := atMatrix K ![GL2.h₁ K,GL2.u K,GL2.v K]
  let p := GL2.atMatrix K ![f (h K),f (u K),f (v K),f (h K)]
  have ha : (group K).polyD.equations ≤ Ideal.comap s (GL2.D K).equations := by
    rw [equations,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_add,map_pow,map_mul,
      atMatrix_h,atMatrix_u,atMatrix_v]
    exact Ideal.subset_span ⟨GL2.h₁ K,GL2.d_h₁ K⟩
  have hb : (GL2.D K).equations.radical ≤ RingHom.ker p := by
    rw [GL2.radical,Ideal.span_le]
    rintro _ (rfl | he)
    · change p (GL2.h₁ K + GL2.h₂ K) = 0
      rw [map_add,GL2.atMatrix_h₁,GL2.atMatrix_h₂]
      exact twice K (f (h K))
    · rw [Set.mem_singleton_iff.mp he]
      change p (GL2.h₁ K ^ 2 + GL2.u K * GL2.v K) = 0
      rw [map_add,map_pow,map_mul,GL2.atMatrix_h₁,GL2.atMatrix_u,GL2.atMatrix_v]
      exact hf
  have he : p.comp s = f := by
    apply jet_ext K
    · rw [AlgHom.comp_apply,atMatrix_h]
      exact GL2.atMatrix_h₁ K _
    · rw [AlgHom.comp_apply,atMatrix_u]
      exact GL2.atMatrix_u K _
    · rw [AlgHom.comp_apply,atMatrix_v]
      exact GL2.atMatrix_v K _
  rintro x ⟨n,hn⟩
  rw [RingHom.mem_ker,← he]
  exact hb (show s x ∈ (GL2.D K).equations.radical from ⟨n,by rw [← map_pow]; exact ha hn⟩)

theorem lie_reduced : IsReduced ((group K).Q ⧸ (group K).polyD.equations) := by
  let f := Ideal.Quotient.mkₐ K (group K).polyD.equations
  have he : (group K).polyD.equations = (group K).polyD.equations.radical := by
    refine le_antisymm Ideal.le_radical ?_
    have hf : f (h K)^2 + f (u K) * f (v K) = 0 := by
      rw [← map_pow,← map_mul,← map_add]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨h K,d_h K⟩)
    exact fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mp (factors K f hf hx)
  rw [he]
  exact reduced_quotient _

omit [CharP K 2] in
theorem diag : π K (a K) = π K (e K) := by
  rw [← σ_a,← sub_eq_zero,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨a K,rfl⟩)

theorem cone_relation : (π K (a K) + 1)^2 + π K (b K) * π K (c K) = 0 := by
  have hd := congrArg (π K) (det_relation K)
  rw [map_sub,map_mul,map_mul,← diag,map_one] at hd
  have ht : π K (a K) + π K (a K) = 0 := twice K _
  calc
    _ = (π K (a K) * π K (a K) - π K (b K) * π K (c K)) +
        (π K (a K) + π K (a K)) + 1 + (π K (b K) * π K (c K) + π K (b K) * π K (c K)) := by ring
    _ = 0 := by rw [hd,ht,twice K,add_zero,add_zero,twice K]

def toGroup : N K →ₐ[K] B K :=
  Ideal.Quotient.liftₐ _ (atMatrix K ![π K (a K) + 1,π K (b K),π K (c K)]) (by
    apply factors
    rw [atMatrix_h,atMatrix_u,atMatrix_v]
    exact cone_relation K)

def unipotent : Mat (N K) :=
  matrix (res K (h K)+1) (res K (u K)) (res K (v K)) (res K (h K)+1) (by
    rw [square_on_cone]
    calc
      _ = 1 + (res K (h K) + res K (h K)) := by ring
      _ = 1 := by rw [twice K,add_zero])

def translate : Coord K →ₐ[K] N K := evaluate K (unipotent K)

theorem translate_a : translate K (a K) = res K (h K)+1 := eval_entry K _ 0 0
theorem translate_b : translate K (b K) = res K (u K) := eval_entry K _ 0 1
theorem translate_c : translate K (c K) = res K (v K) := eval_entry K _ 1 0
theorem translate_e : translate K (e K) = res K (h K)+1 := eval_entry K _ 1 1

theorem fixes : (translate K).comp (group K).σ = translate K := by
  apply hom_ext K
  intro i j
  rw [AlgHom.comp_apply]
  fin_cases i <;> fin_cases j
  · change translate K ((group K).σ (a K)) = translate K (a K)
    rw [σ_a,translate_e,translate_a]
  · change translate K ((group K).σ (b K)) = translate K (b K)
    rw [σ_b]
  · change translate K ((group K).σ (c K)) = translate K (c K)
    rw [σ_c]
  · change translate K ((group K).σ (e K)) = translate K (e K)
    rw [σ_e,translate_a,translate_e]

theorem restrict_translate : (toGroup K).comp (translate K) = π K := by
  have ha : toGroup K (res K (h K)) = π K (a K) + 1 := atMatrix_h K _
  have hb : toGroup K (res K (u K)) = π K (b K) := atMatrix_u K _
  have hc : toGroup K (res K (v K)) = π K (c K) := atMatrix_v K _
  apply hom_ext K
  intro i j
  rw [AlgHom.comp_apply]
  fin_cases i <;> fin_cases j
  · change toGroup K (translate K (a K)) = π K (a K)
    rw [translate_a,map_add,map_one,ha,add_assoc,twice K,add_zero]
  · change toGroup K (translate K (b K)) = π K (b K)
    rw [translate_b,hb]
  · change toGroup K (translate K (c K)) = π K (c K)
    rw [translate_c,hc]
  · change toGroup K (translate K (e K)) = π K (e K)
    rw [translate_e,map_add,map_one,ha,add_assoc,twice K,add_zero,diag]

theorem group_reduced : IsReduced (Coord K ⧸ Inversion.equations (group K).σ) := by
  have ht : Inversion.equations (group K).σ ≤ RingHom.ker (translate K) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change translate K (x - (group K).σ x) = 0
    rw [map_sub,sub_eq_zero]
    exact (DFunLike.congr_fun (fixes K) x).symm
  have he : Inversion.equations (group K).σ = (Inversion.equations (group K).σ).radical := by
    refine le_antisymm Ideal.le_radical ?_
    intro x hx
    have hz : translate K x = 0 := radical_le_ker _ _ (group K).polyD.cone_reduced ht hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π K x = 0
    rw [← restrict_translate,AlgHom.comp_apply,hz,map_zero]
  rw [he]
  exact reduced_quotient _

end
end PhaseTwo.ManuscriptLate.SpTwo
