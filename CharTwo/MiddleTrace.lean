import CharTwo.MiddleIntegral
import CharTwo.VertexHaar

/-!
# Applying the Haar trace to lifted leading terms

On the cell, a positive differential along each outside variable
preserves the middle label. The antipode reverses the positive word.
Its value at the identity is unchanged, and the positive trace
commutes with all upper translations.
-/
namespace CharTwo.AffineGroup.Flag.Data.SectionData
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)
  {a b c : F.P} {x y : A} {u v : G.Point K}


open CharTwo.AffineGroup.Cartier
variable [CharP K 2] [Algebra.FiniteType K A] (h : q.parameters.RootSpaces) {f g : A}
include h

theorem upper_derivatives (l : List ↥d.roots)
    (he : ∀ w ∈ F.U, G.regular f w = G.regular g w) :
    ∀ w ∈ F.U, G.regular (q.parameters.P l f) w = G.regular (q.parameters.P l g) w := by
  induction l with
  | nil => exact he
  | cons i l ih =>
    let r := q.parameters.root _ i.property
    intro w hw
    change G.regular (field G r.plus.vector _) w = G.regular (field G r.plus.vector _) w
    rw [parameter_value q.separates,parameter_value q.separates]
    apply congrArg (fun p : Polynomial K => p.coeff 1)
    apply Polynomial.funext
    intro t
    rw [← Point.specializeAt_eval,← Point.specializeAt_eval,r.plus.path_at,
      ← G.regular_apply,← G.regular_apply,G.regular_left,G.regular_left,inv_inv]
    exact ih _ (h.upper_mul _ hw _ (r.positive t))

theorem upper_inv_trace (x : A) (hv : v ∈ F.U) :
    G.regular (q.parameters.traceOp (G.σ x)) v = G.regular (q.parameters.traceOp x) v⁻¹ := by
  have he := h.trace_inv q.separates v⁻¹ x
  rw [G.regular_apply,← Point.inv_eval,inv_inv,h.trace_upper (unipotents_inv hv),
    ← G.regular_one,G.regular_right,one_mul] at he
  exact he

theorem middle_trace (a : F.P)
    (he : ∀ u ∈ F.U, ∀ v ∈ F.U, q.middle a f u v = G.regular x u⁻¹ * G.regular y v⁻¹)
    (hu : u ∈ F.U) (hv : v ∈ F.U) :
    q.middle a (q.parameters.traceOp f) u v =
      G.regular x u⁻¹ * G.regular (q.parameters.traceOp y) v⁻¹ := by
  let z := G.regularL q.representative.n⁻¹ (d.regular_split.proj a (G.regularL u f))
  have hz : ∀ w ∈ F.U, G.regular z w = G.regular (G.regular x u⁻¹ • G.σ y) w := by
    intro w hw
    rw [show z = _ from rfl,G.regular_left,inv_inv,map_smul,Pi.smul_apply,smul_eq_mul,
      G.regular_apply (G.σ y),← Point.inv_eval]
    exact he u hu w hw
  have ht : G.regular (q.parameters.traceOp z) v =
      G.regular (q.parameters.traceOp (G.regular x u⁻¹ • G.σ y)) v :=
    q.upper_derivatives h _ hz v hv
  have hp := d.regular_split.natural d.regular_split q.parameters.traceOp
    (fun g _ => q.parameters.trace_left q.separates g) a (G.regularL u f)
  rw [show z = _ from rfl,RootGroups.trace_left _ q.separates,G.regular_left,inv_inv,
    hp,RootGroups.trace_left _ q.separates,map_smul,map_smul,Pi.smul_apply,smul_eq_mul,
    q.upper_inv_trace h y hv] at ht
  exact ht

theorem middle_both (a : F.P)
    (he : ∀ u ∈ F.U, ∀ v ∈ F.U, q.middle a f u v = G.regular x u⁻¹ * G.regular y v⁻¹)
    (hu : u ∈ F.U) (hv : v ∈ F.U) :
    q.middle a (q.bothTrace f) u v =
      G.regular (q.parameters.traceOp x) u⁻¹ * G.regular (q.parameters.traceOp y) v⁻¹ := by
  have hf : ∀ r ∈ F.U, ∀ s ∈ F.U,
      q.middle (-d.w₀ a) (G.σ (q.parameters.traceOp f)) r s =
      G.regular (q.parameters.traceOp y) r⁻¹ * G.regular x s⁻¹ := by
    intro r hr s hs
    rw [middle_inv,map_neg,q.representative.involution,neg_neg,q.middle_trace h a he hs hr,mul_comm]
  rw [bothTrace,middle_inv,q.middle_trace h _ hf hv hu,mul_comm]

theorem middle_both_zero
    (he : ∀ u ∈ F.U, ∀ v ∈ F.U, q.middle a f u v = 0)
    (hu : u ∈ F.U) (hv : v ∈ F.U) : q.middle a (q.bothTrace f) u v = 0 := by
  have h0 := q.middle_both h a (f := f) (x := 0) (y := 0) (fun i hi j hj => by
    rw [he i hi j hj,map_zero,Pi.zero_apply,zero_mul]) hu hv
  simpa only [map_zero,Pi.zero_apply,mul_zero] using h0

variable {q}
omit h [CharP K 2] [Algebra.FiniteType K A] in
include q in
theorem proper_step (a : F.P) :
    d.properHeight (d.rootSum + (a+a)) = d.properHeight d.rootSum + 2*d.properHeight a := by
  rw [q.expansion.proper_shift q.root_sum_mem,← two_smul ℕ a,d.proper_nsmul]
  rfl

theorem Lifts.descend (hh : q.Haar) {z : A} (hz : q.parameters.traceOp z = 1)
    (hl : q.Lifts (d.rootSum + (a+a)) (x^2*z) (y^2*z)) : q.Lifts a x y := by
  obtain ⟨f,hf⟩ := hl
  obtain ⟨g,hg⟩ := hh f
  refine ⟨g,fun u hu v hv => ?_,fun u hu v hv b hb hn => ?_⟩
  · apply frobenius_inj K 2
    rw [frobenius_def,frobenius_def,← hg _ hu _ hv a,
      q.middle_both h _ hf.top hu hv,RootGroups.trace_semi,RootGroups.trace_semi,hz,
      mul_one,mul_one,map_pow,map_pow,Pi.pow_apply,Pi.pow_apply,mul_pow]
  have hn' : d.rootSum + (b+b) ≠ d.rootSum + (a+a) := by
    intro he
    apply hn
    funext j
    have := congrFun (add_left_cancel he) j
    simp only [Pi.add_apply] at this
    omega
  have hn'' : d.properHeight (d.rootSum+(a+a)) ≤ d.properHeight (d.rootSum+(b+b)) := by
    rw [q.proper_step,q.proper_step]
    omega
  apply frobenius_inj K 2
  rw [frobenius_def,map_zero,← hg _ hu _ hv b]
  exact q.middle_both_zero h (fun r hr s hs => hf.off _ hr _ hs _ hn'' hn') hu hv

end
end CharTwo.AffineGroup.Flag.Data.SectionData
