import PhaseTwo.ManuscriptLateSODensity

/-! # Corollary 12.4, the reduced rank scheme is an orthogonal orbit closure -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite
variable [CharP K 2]

def OnLocus (r : ℕ) (T : End n alt K) : Prop := Lie T ∧ T ^ 2 = 0 ∧ T.rank ≤ r

theorem locus_coordinates (T : End n alt K) :
    OnLocus r T ↔ ∃ (P : Mat n K) (v : Vec n K),
      RankPoint r alt P v ∧ T = operator alt P v := by
  constructor
  · rintro ⟨h,hs,hr⟩
    obtain ⟨P,v,ha,hv,rfl⟩ := (lie_coordinates _).mp h
    exact ⟨P,v,⟨ha,hv,hs,hr⟩,rfl⟩
  rintro ⟨P,v,⟨ha,hv,hs,hr⟩,rfl⟩
  exact ⟨(lie_coordinates _).mpr ⟨P,v,ha,hv,rfl⟩,hs,hr⟩

theorem ref_mem (alt : Bool) (n r : ℕ) (K : Type) [Field K] [CharP K 2] :
    OnLocus r (reference alt n r K) :=
  (locus_coordinates _).mpr ⟨_,_,base_point alt n r K,rfl⟩

theorem Preserves.pair {g : End n alt K} (h : Preserves g) (x y : Space n alt K) :
    polar (g.mulVec x ∘ Sum.inl) (g.mulVec y ∘ Sum.inl) =
      polar (x ∘ Sum.inl) (y ∘ Sum.inl) := by
  have he := h.norm (x+y)
  rw [Matrix.mulVec_add,form_add,form_add,h.norm,h.norm] at he
  exact add_left_cancel he

theorem conjugate_mem {T U : End n alt K} (h : Conjugate T U) (ht : OnLocus r T) :
    OnLocus r U := by
  obtain ⟨g,⟨⟨hg,hu⟩,_⟩,he⟩ := h
  obtain ⟨hl,hs,hr⟩ := ht
  have hT := (lie_test T).mp hl
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨(lie_test U).mpr ⟨?_,?_⟩,?_,?_⟩
  · intro i t
    have hh := congrArg (fun m : End n alt K => m i (.inr t)) he
    simp only [Matrix.mul_apply,hT.1,mul_zero,sum_const_zero,hg.fixed,Matrix.one_apply,
      mul_ite,mul_one,sum_ite_eq',mem_univ,ite_true] at hh
    exact hh.symm
  · intro x
    obtain ⟨y,rfl⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu) x
    rw [Matrix.mulVec_mulVec,← he,← Matrix.mulVec_mulVec,hg.pair]
    exact hT.2 y
  · apply hu.mul_right_cancel
    rw [pow_two,mul_assoc,← he,← mul_assoc,← he,mul_assoc,← pow_two,hs,mul_zero,zero_mul]
  rw [← Matrix.rank_mul_eq_left_of_isUnit_det g U hd,← he,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hd]
  exact hr

def universalOp (K : Type) [Field K] (n : ℕ) (alt : Bool) :=
  operator alt (spGenP K n) (spGenV K n)

omit [CharP K 2] in
theorem eval_operator {P : Mat n K} (ha : Alternating P) (v : Vec n K) :
    (evaluation K P v).comp (evalMatrix (universalOp K n alt)) =
      evalMatrix (operator alt P v) := by
  rw [evalMatrix_comp,universalOp]
  have he := operator_map alt (spGenP K n) (spGenV K n) (evaluation K P v).toRingHom
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Pf.eval_p ha,Pf.eval_v] at he
  rw [he]

theorem orbit_closure [IsAlgClosed K] (hr : 1 ≤ r) (hn : r ≤ n) (he : alt = true → Even r)
    (f : MatPoly (Index n alt) K) :
    (∀ T : End n alt K, OnLocus r T → evalMatrix T f = 0) ↔
      ∀ T : End n alt K, Conjugate (reference alt n r K) T → evalMatrix T f = 0 := by
  refine ⟨fun h _ hg => h _ (conjugate_mem hg (ref_mem _ _ _ _)),fun h => ?_⟩
  have hz : evalMatrix (universalOp K n alt) f ∈ locusIdeal K n r alt := by
    apply dense_orbit hr hn he
    intro P v hp hg
    rw [← AlgHom.comp_apply,eval_operator hp.1]
    exact h _ hg
  intro T ht
  obtain ⟨P,v,hp,rfl⟩ := (locus_coordinates _).mp ht
  rw [← eval_operator hp.1,AlgHom.comp_apply]
  exact (locus_test K _).mp hz _ _ hp

end
end PhaseTwo.ManuscriptLate.SO
