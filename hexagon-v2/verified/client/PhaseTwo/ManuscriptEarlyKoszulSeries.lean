import PhaseTwo.ManuscriptEarlyKoszulCeil
import PhaseTwo.ManuscriptEarlyKoszulColorStep

/-! # The multisection ring and its twists -/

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

/-- Keep the multidegree separate even when different indices give the same weight. -/
structure Series (d : F.Data) (R : RingParts K A I) where
  weight : D I →+ F.P
  dominant {a : D I} : 0 ≤ a → d.Dominant (weight a)
  piece {a : D I} : 0 ≤ a → R a = d.inducedSpace (weight a)

omit [Fintype I] [CharP K 2] [Algebra.FiniteType K A] in
theorem Series.mem (S : Series d R) {x : A} (hx : x ∈ R a) :
    x ∈ d.inducedSpace (S.weight a) := by
  by_cases h : x = 0
  · rw [h];exact Submodule.zero_mem _
  · rwa [← S.piece (R.pos hx h)]

omit [CharP K 2] in
theorem finite_spaces (q : d.SectionData) (μ : F.P) : Module.Finite K (d.inducedSpace μ) :=
  inducedSpace_finite q.big (q.parameters.contracts q.positive) q.representative
    (q.opposes.reverses q.representative) μ

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem constant_space (q : d.SectionData) : d.inducedSpace 0 = Submodule.span K {1} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr inducedSpace_one)
  intro x hx
  let c := G.ε x
  have h : x - c • (1:A) = 0 := by
    refine inducedSpace_zero q.big (q.parameters.contracts q.positive) q.representative
      (q.opposes.reverses q.representative)
      ((d.inducedSpace 0).sub_mem hx ((d.inducedSpace 0).smul_mem c inducedSpace_one))
      (n := 1) ?_ ?_
    · rw [d.height_zero];decide
    rw [pow_one,G.mem_m,map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_eq_zero]
  exact Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp h).symm⟩

def ringOf (q : d.SectionData) (w : D I →+ F.P) : RingParts K A I where
  part a := if 0 ≤ a then d.inducedSpace (w a) else ⊥
  zero := by rw [ite_eq_left le_rfl,map_zero,constant_space q]
  mul {a b x y} hx hy := by
    split at hx
    · next ha =>
      split at hy
      · next hb =>
        rw [ite_eq_left (add_nonneg ha hb),map_add]
        exact inducedSpace_mul hx hy
      · rw [Submodule.mem_bot] at hy
        rw [hy,mul_zero];exact Submodule.zero_mem _
    · rw [Submodule.mem_bot] at hx
      rw [hx,zero_mul];exact Submodule.zero_mem _
  pos {a x} hx hn := by
    split at hx
    · assumption
    · rw [Submodule.mem_bot] at hx
      exact (hn hx).elim
  finite a := by
    by_cases h : 0 ≤ a
    · rw [ite_eq_left h];exact finite_spaces q _
    · rw [ite_eq_right h];exact Module.Finite.iff_fg.mpr Submodule.fg_bot

def seriesOf (q : d.SectionData) (w : D I →+ F.P) (h : ∀ a, 0 ≤ a → d.Dominant (w a)) :
    Series d (ringOf q w) := ⟨w,fun ha => h _ ha,fun ha => ite_eq_left ha⟩

end
end PhaseTwo.Manuscript.Koszul
