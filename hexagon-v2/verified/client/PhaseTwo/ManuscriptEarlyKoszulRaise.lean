import PhaseTwo.ManuscriptEarlyKoszulEndpoint
import PhaseTwo.ManuscriptEarlyKoszulTransfer
import PhaseTwo.ManuscriptEarlyKoszulTwistStride

/-! # Fourth powers and matrix descent on homogeneous pieces -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ}

variable (S : Series d R) {J : Type} [Fintype J] {s : Seed d} (H : Frame s J)
  (q : d.SectionData) {x : A}
open PhaseTwo.Manuscript.Koszul.Frame

omit [Fintype I] [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem four_eq (μ : F.P) : four μ = (4:ℕ) • μ := by
  rw [show (4:ℕ) = 2*2 by decide,mul_smul,two_smul,two_smul]

abbrev R4 (R : RingParts K A I) := R.stride (by decide : 0 < 4)
abbrev Series.fourth (S : Series d R) := S.stride (by decide : 0 < 4)

omit [Fintype I] [Algebra.FiniteType K A] [CharP K 2] in
theorem Series.fourth_weight (a : D I) : S.fourth.weight a = four (S.weight a) := by
  rw [four_eq]
  exact S.stride_weight _ a

omit [Fintype I] [Algebra.FiniteType K A] [CharP K 2] in
theorem Series.fourth_mem (hx : x ∈ R4 R a) : x ∈ d.inducedSpace (four (S.weight a)) := by
  rw [← S.fourth_weight]
  exact S.fourth.mem hx

include S in
omit [Fintype I] [Algebra.FiniteType K A] [CharP K 2] in
theorem Series.pow_mem (hx : x ∈ R a) : x^4 ∈ R4 R a := by
  by_cases hn : x = 0
  · rw [hn,zero_pow (by decide : (4:ℕ) ≠ 0)];exact Submodule.zero_mem _
  rw [S.fourth.piece (R.pos hx hn),S.fourth_weight]
  exact Seed.fourth_mem (S.mem hx)

def Series.power (S : Series d R) : Scalar R (R4 R) := by
  let := G.coordinate_char
  exact ⟨(frobenius A 2).comp (frobenius A 2),fun hx => by
    rw [RingHom.comp_apply,frobenius_def,frobenius_def,← pow_mul]
    exact S.pow_mem hx⟩

omit [Fintype I] [Algebra.FiniteType K A] in
theorem Series.power_eq (x : A) : S.power.hom x = x^4 := by
  change (x^2)^2 = _
  rw [← pow_mul]

def Frame.representation : Expand (R4 R) R (J × J) where
  mat := H.result
  mem {a x} hx i j := by
    by_cases h : 0 ≤ a
    · rw [S.piece h]
      exact H.result_mem (S.fourth_mem hx) i j
    · have hx' := (R4 R).reg.of_neg hx h
      rw [hx',H.result_zero]
      exact Submodule.zero_mem _
  zero := H.result_zero
  add hx hy := H.result_add (S.fourth_mem hx) (S.fourth_mem hy)
  mul hx hy := H.result_mul (S.fourth_mem hx) (S.fourth_mem hy)

def Frame.pairing : Pairing S.power (H.representation S) where
  e := H.endpoint s.top
  mem j := by
    rw [R.zero,← constant_space s.q]
    exact H.endpoint_mem (μ := 0) (by simp [nextWeight,four,twice,s.top_mem]) j
  split := H.endpoint_distinguished
  law hx j := by
    change (∑ i, H.result (S.power.hom _) i j * H.endpoint s.top i) = _
    rw [S.power_eq,← H.endpoint_mul (Seed.fourth_mem (S.mem hx))
      (μ := _) (ν := 0) (by simp [nextWeight,four,twice,s.top_mem]),mul_comm _ s.top]
    exact H.endpoint_law (S.mem hx) j

end
end PhaseTwo.Manuscript.Koszul
