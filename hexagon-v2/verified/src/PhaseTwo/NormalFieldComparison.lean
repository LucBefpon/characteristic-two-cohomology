import PhaseTwo.NormalFieldSpan

/-! # Base change of the literal integral closure along algebraic field extensions -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B C U W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing U] [Algebra L U] [CommRing W] [Algebra L W]
    {f : B →+* U} {g : C →+* W} (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    {i : B →ₐ[K] C} {j : U →ₐ[L] W}
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {X' : (G.extendField L).AlgebraAction U} {Y' : (G.extendField L).AlgebraAction W}
variable [IsDomain B] [IsDomain U]

theorem common {I : Type} (s : Finset I) (v : I → C)
    (hr : ∀ z : C, ∃ a b : B, b ≠ 0 ∧ z * i b = i a) :
    ∃ b : B, b ≠ 0 ∧ ∀ k ∈ s, ∃ a, v k * i b = i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert k s _ ih =>
    obtain ⟨a,b,hb',hv⟩ := hr (v k)
    obtain ⟨d,hd,ht⟩ := ih
    refine ⟨b*d,mul_ne_zero hb' hd,fun l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact ⟨a*d,by rw [map_mul,← mul_assoc,hv,map_mul]⟩
    obtain ⟨e,he⟩ := ht l hl
    exact ⟨e*b,by rw [mul_comm b,map_mul,← mul_assoc,he,map_mul]⟩

theorem norm_independent (s : Finset (Scalar.Idx K L)) (v : Scalar.Idx K L → Norm B)
    (hz : ∑ k ∈ s, Scalar.basis K L k • normMap hb (v k) = 0) {k : Scalar.Idx K L} (hk : k ∈ s) :
    v k = 0 := by
  classical
  obtain ⟨b,hb',h⟩ := common s v (norm_fractions (K := K))
  have ha (t : Scalar.Idx K L) : ∃ a, t ∈ s → v t * toNorm K B b = toNorm K B a := by
    by_cases ht : t ∈ s
    · obtain ⟨a,he⟩ := h t ht
      exact ⟨a,fun _ => he⟩
    exact ⟨0,fun e => (ht e).elim⟩
  choose a he using ha
  have h₀ : ∑ t ∈ s, Scalar.basis K L t • f (a t) = 0 := by
    apply toNorm_injective (K := L)
    rw [map_sum,map_zero]
    refine Eq.trans ?_ (show (∑ t ∈ s, Scalar.basis K L t • normMap hb (v t)) *
      normMap hb (toNorm K B b) = 0 by rw [hz,zero_mul])
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t ht => by
      rw [map_smul,smul_mul_assoc,← map_mul,he _ ht,normMap_apply]
  have he' := he k hk
  rw [hb.independent s a h₀ hk,map_zero] at he'
  exact (mul_eq_zero.mp he').resolve_right ((map_ne_zero_iff _ toNorm_injective).mpr hb')

theorem comparison [Algebra.IsIntegral K L]
    (hx : ∀ x, X'.ρ (f x) = hb.coactionMap A (X.ρ x))
    (h : Criterion X') : Scalar.Extends K L (normMap hb) :=
  Scalar.Extends.recognize (normMap_scalar hb) (norm_span hb hx h)
    (fun _ _ hz _ hk => norm_independent hb _ _ hz hk)

end PhaseTwo.NormalField
