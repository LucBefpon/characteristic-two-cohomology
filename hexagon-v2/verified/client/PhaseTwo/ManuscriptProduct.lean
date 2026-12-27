import PhaseTwo.ManuscriptProductExpansion
import LeviCheck.Power

/-!
# Multiplication of induced sections for Corollary 10.2

A Frobenius power of a section of a sum of dominant weights is a sum
of products by the power lemma for the principal minor. The trace
identity descends once for each power.
-/
namespace PhaseTwo.ManuscriptProduct
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular MvPolynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {q : d.SectionData} {a b : F.P} {x y z : A}

open scoped Pointwise
open LeviCheck.Power

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem split_piece (hx : x ∈ d.inducedSpace a) (hy : y ∈ d.inducedSpace b) (n : ℕ) :
    piece G (x*y) n ≤ d.inducedSpace (n • a) * d.inducedSpace (n • b) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  have hh (i : Fin n) : G.regularL (g i) (x*y) = G.regularL (g i) x * G.regularL (g i) y :=
    map_mul (Arc.leftPull (g i)) _ _
  simp only [hh,Finset.prod_mul_distrib]
  exact Submodule.mul_mem_mul (piece_induced hx _ (piece_prod x g))
    (piece_induced hy _ (piece_prod y g))

theorem descend (red : G.Reductive) (d : F.Data) (m : ℕ)
    (hx : x^(2^m : ℕ) ∈ d.inducedSpace ((2^m : ℕ) • a) * d.inducedSpace ((2^m : ℕ) • b)) :
    x ∈ d.inducedSpace a * d.inducedSpace b := by
  induction m with
  | zero => simpa only [pow_zero,pow_one,one_smul] using hx
  | succ m ih =>
    rw [pow_succ,pow_mul,Nat.mul_comm _ 2,mul_smul,mul_smul,two_smul,two_smul] at hx
    exact ih (descend_square red d hx)

theorem multiplication (red : G.Reductive) (d : F.Data)
    (ha : d.Dominant a) (hb : d.Dominant b) :
    d.inducedSpace a * d.inducedSpace b = d.inducedSpace (a+b) := by
  apply le_antisymm
  · intro x hx
    exact Submodule.mul_induction_on hx (fun _ hu _ hv => inducedSpace_mul hu hv)
      (fun _ _ => Submodule.add_mem _)
  intro x hx
  have hf := principalMinor_spec red F d _ ha
  have hg := principalMinor_spec red F d _ hb
  have hab : d.Dominant (a+b) := fun c hc => by
    rw [add_pair]
    exact add_nonneg (ha c hc) (hb c hc)
  obtain ⟨m,hm⟩ := section_power_of_minor red d hab (hf.mul hg) x hx
  have sep := G.separating_of_smooth red.smooth
  exact descend red d m (split_piece (d := d) (hf.induced sep) (hg.induced sep) _ hm)

end
end PhaseTwo.ManuscriptProduct
