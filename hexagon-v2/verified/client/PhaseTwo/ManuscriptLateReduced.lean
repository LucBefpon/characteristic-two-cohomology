import PhaseTwo.SpanWhole
import CharTwo.VertexMatrixConeJets

/-! # Theorem 12.6, the two unreduced equation ideals and the span test

The restricted square has no linear term. Inversion minus the identity also
has order at least two. Thus reducedness of either scheme forces the whole
Lie algebra to be spanned by restricted square-zero vectors.
-/

namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.DualTest CharTwo.Symbol.Jets
open MvPolynomial PhaseTwo.Span
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

/-- The inversion equalizer is the square-one scheme over all test rings. -/
theorem raw_group_test {R : Type} [CommRing R] [Algebra K R] (g : G.Point R) :
    Inversion.equations G.σ ≤ RingHom.ker g.eval ↔ g^2 = 1 := by
  rw [G.point_sq_iff]
  constructor
  · intro h a
    have he : g.eval (a - G.σ a) = 0 := h (Ideal.subset_span ⟨a,rfl⟩)
    rwa [map_sub,sub_eq_zero,eq_comm] at he
  intro h
  apply Ideal.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact RingHom.mem_ker.mpr (by rw [map_sub,h,sub_self])

private theorem radical_le {B : Type} [CommRing B] (I : Ideal B) (h : IsReduced (B ⧸ I)) :
    I.radical ≤ I := by
  rintro f ⟨n,hn⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact IsNilpotent.eq_zero ⟨n,by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩

variable [CharP K 2]

theorem raw_group_order (G : AffineGroup K A) : Inversion.equations G.σ ≤ G.m^2 := by
  apply Ideal.span_le.mpr
  rintro _ ⟨a,rfl⟩
  change a - G.σ a ∈ G.m^2
  rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left (CharTwo.twice K (G.σ a))]
  exact G.transfer_mem_sq a

theorem raw_group_tangent (v : G.lie) (f : A) (hf : f ∈ Inversion.equations G.σ) :
    v.val.lin f = 0 := by
  have he := ((mem_lie _).mp v.property).op_pow 1 (raw_group_order G hf)
  rw [pow_one,G.mem_m,Dual.op_counit] at he
  exact he

variable [Algebra.FiniteType K A]

def direction (v : G.lie) : A →ₗ[K] Trunc K 2 :=
  epsilon K • G.scalarLie (Trunc K 2) v

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem derives (v : G.lie) :
    DerivesAt (1 : G.Point (Trunc K 2)) (direction v) := by
  intro x y
  simp only [direction,LinearMap.smul_apply,smul_eq_mul,scalarLie_derives v x y]
  ring

/-- Every direction gives a dual-number point of the original Lie scheme. -/
theorem raw_lie_tangent (v : G.lie) :
    G.polyD.equations ≤ RingHom.ker (G.ofVector (direction v)) := by
  rw [G.vector_equations,G.vector_ofVector (derives v)]
  apply LinearMap.ext
  intro a
  rw [G.conv_apply,LinearMap.zero_apply]
  induction G.Δ a using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy,add_zero]
  | tmul x y =>
    rw [pair_tmul]
    simp only [direction,LinearMap.smul_apply,smul_eq_mul]
    rw [mul_mul_mul_comm,epsilon_square,zero_mul]

theorem raw_lie_linear (f : Module.Dual K G.lie)
    (hf : G.model.linear f ∈ G.polyD.equations) : f = 0 := by
  obtain ⟨a,rfl⟩ := G.jetCovector_surjective f
  apply LinearMap.ext
  intro v
  have he : G.vector (G.ofVector (direction v)) a = 0 := raw_lie_tangent v hf
  rw [G.vector_ofVector (derives v)] at he
  change epsilon K * algebraMap K (Trunc K 2) (v.val.lin a) = 0 at he
  rw [mul_comm,← Algebra.smul_def] at he
  have hε : slope K K (epsilon K) = 1 := by
    change slope K K (cut K 2 Polynomial.X) = _
    rw [slope_cut,Polynomial.coeff_X_one]
  have hz := congrArg (slope K K) he
  rw [map_smul,hε,smul_eq_mul,mul_one,map_zero] at hz
  exact hz

variable [IsAlgClosed K]

theorem raw_group_span (red : G.Reductive)
    (h : IsReduced (A ⧸ Inversion.equations G.σ)) : nullSpan G = ⊤ := by
  rw [← whole red]
  apply top_unique
  intro v _ f hf
  apply raw_group_tangent
  apply radical_le _ h
  apply (Vertex.vanishes_iff_radical K _ _).mp
  intro p hp
  exact hf ⟨p⟩ ((raw_group_test (G := G) ⟨p⟩).mp hp)

theorem raw_lie_span (G : AffineGroup K A)
    (h : IsReduced (G.Q ⧸ G.polyD.equations)) : nullSpan G = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  apply raw_lie_linear f
  apply radical_le _ h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change G.polyD.restrict (G.model.linear f) = 0
  apply CharTwo.PhaseTwo.AC.cone_ext (G := G)
  intro x
  rw [coneEval_poly,Restricted.atVector_linear,map_zero]
  exact (Submodule.mem_dualAnnihilator _).mp hf x.val (Submodule.subset_span x.property)

/-- The same obstruction applies to both original square equations. -/
theorem nonreduced_of_proper_span (red : G.Reductive) (h : nullSpan G ≠ ⊤) :
    ¬ IsReduced (G.Q ⧸ G.polyD.equations) ∧ ¬ IsReduced (A ⧸ Inversion.equations G.σ) :=
  ⟨fun hr => h (raw_lie_span G hr),fun hr => h (raw_group_span red hr)⟩

end
end PhaseTwo.ManuscriptLate
