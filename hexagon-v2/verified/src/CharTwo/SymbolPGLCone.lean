import CharTwo.SymbolPGLDifferential
import CharTwo.SymbolSLCone

/-!
# The adjoint restricted nullcone

The unreduced equations are ℓ², ℓu, ℓv. Killing the radical gives an
actual polynomial plane with independent coordinates u and v.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type

theorem equations : (D K).equations = Ideal.span {l K^2,l K*u K,l K*v K} := by
  apply le_antisymm
  · let I := Ideal.span {l K^2,l K*u K,l K*v K}
    apply Ideal.span_le.mpr
    rintro _ ⟨z,rfl⟩
    obtain ⟨p,rfl⟩ := (cotangent K).surjective z
    change (D K).d (tangentMap K p) ∈ I
    induction p using MvPolynomial.induction_on with
    | C a => rw [C_eq_algebraMap,AlgHom.commutes,Derivation.map_algebraMap];exact I.zero_mem
    | add p q hp hq => rw [map_add,map_add];exact I.add_mem hp hq
    | mul_X p i hp =>
      have hi : (D K).d (tangentMap K (X i)) ∈ I := by
        fin_cases i
        · change (D K).d (tangentMap K (X 0)) ∈ I
          rw [tangent_l,d_l]
          exact Ideal.subset_span (by simp)
        · change (D K).d (tangentMap K (X 1)) ∈ I
          rw [tangent_u,d_u]
          exact Ideal.subset_span (by simp)
        · change (D K).d (tangentMap K (X 2)) ∈ I
          rw [tangent_v,d_v]
          exact Ideal.subset_span (by simp)
      rw [map_mul,Differential.product]
      exact I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_left _ hp)
  apply Ideal.span_le.mpr
  rintro z (rfl | rfl | h)
  · exact Ideal.subset_span ⟨l K,d_l K⟩
  · exact Ideal.subset_span ⟨u K,d_u K⟩
  · rw [Set.mem_singleton_iff.mp h];exact Ideal.subset_span ⟨v K,d_v K⟩

abbrev N := (group K).Cone
abbrev res := (D K).restrict
abbrev P := SL2.P K
abbrev U : P K := X 0
abbrev V : P K := X 1

theorem res_l : res K (l K) = 0 := by
  let := (D K).cone_reduced
  apply IsNilpotent.eq_zero
  exact ⟨2,by rw [←map_pow,←d_l];exact (D K).restrict_boundary _⟩

variable {R : Type} [CommRing R] [Algebra K R]

theorem on_cone [IsReduced R] (p : Q K →ₐ[K] R) :
    (D K).equations.radical ≤ RingHom.ker p ↔ p (l K) = 0 := by
  constructor
  · intro h
    exact h ((D K).restrict_eq_zero.mp (res_l K))
  · intro h
    apply radical_le_ker _ _ inferInstance
    rw [equations,Ideal.span_le]
    rintro z (rfl | rfl | h')
    · rw [SetLike.mem_coe,RingHom.mem_ker,map_pow,h,zero_pow (by decide : 2 ≠ 0)]
    · rw [SetLike.mem_coe,RingHom.mem_ker,map_mul,h,zero_mul]
    · rw [Set.mem_singleton_iff.mp h',SetLike.mem_coe,RingHom.mem_ker,map_mul,h,zero_mul]

abbrev readPlane := offPoint K (U K) (V K)

def planeMap : N K →ₐ[K] P K :=
  Ideal.Quotient.liftₐ _ (readPlane K) fun _ h => (on_cone K _).mpr (off_l K _ _) h

theorem plane_res (z : Q K) : planeMap K (res K z) = readPlane K z := rfl

theorem plane_u : planeMap K (res K (u K)) = U K := off_u K _ _
theorem plane_v : planeMap K (res K (v K)) = V K := off_v K _ _

def fromPlane : P K →ₐ[K] N K := aeval ![res K (u K),res K (v K)]

theorem from_U : fromPlane K (U K) = res K (u K) := aeval_X ![res K (u K),res K (v K)] 0
theorem from_V : fromPlane K (V K) = res K (v K) := aeval_X ![res K (u K),res K (v K)] 1

theorem from_read : (fromPlane K).comp (readPlane K) = res K := by
  apply jet_ext
  · rw [AlgHom.comp_apply,off_l,map_zero,res_l]
  · rw [AlgHom.comp_apply,off_u,from_U]
  · rw [AlgHom.comp_apply,off_v,from_V]

def plane : N K ≃ₐ[K] P K := AlgEquiv.ofAlgHom (planeMap K) (fromPlane K) (by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,AlgHom.id_apply]
  fin_cases i
  · exact (congrArg _ (from_U K)).trans (plane_u K)
  · exact (congrArg _ (from_V K)).trans (plane_v K)) (by
  apply AlgHom.ext
  intro z
  obtain ⟨y,rfl⟩ := (D K).restrict_surjective z
  exact DFunLike.congr_fun (from_read K) y)

theorem radical : (D K).equations.radical = Ideal.span {l K} := by
  apply le_antisymm
  · let I := Ideal.span {l K}
    let f := Ideal.Quotient.mkₐ K I
    have h : f (l K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have he : (f.comp (aeval ![u K,v K])).comp (readPlane K) = f := by
      apply jet_ext
      · rw [AlgHom.comp_apply,off_l,map_zero,h]
      · rw [AlgHom.comp_apply,off_u,AlgHom.comp_apply,U,aeval_X];rfl
      · rw [AlgHom.comp_apply,off_v,AlgHom.comp_apply,V,aeval_X];rfl
    intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f z = 0
    rw [←DFunLike.congr_fun he z,AlgHom.comp_apply,←plane_res]
    have he' : res K z = 0 := (D K).restrict_eq_zero.mpr hz
    rw [he',map_zero,map_zero]
  rw [Ideal.span_singleton_le_iff_mem]
  exact (D K).restrict_eq_zero.mp (res_l K)

end
end CharTwo.PGL2
