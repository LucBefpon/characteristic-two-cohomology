import PhaseTwo.ManuscriptDegreesArtinian

/-! # Homogeneous lifts of any quotient basis give a graded free basis -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Generic
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Normalize
open CharTwo.Extension2C.PoincareAlgebra MvPolynomial

variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {H : ℤ → S → Prop} (L : Grading (algebraMap K S) H)
    {ι σ : Type} [Fintype ι] [Fintype σ] {v : ι → S} {ℓ : σ → S}

theorem lift_basis {n : ℕ} (hs : System K H n ℓ) (hc : Regular.Chain ℓ ∅)
    (b : Module.Basis ι K (S ⧸ generated ℓ Finset.univ))
    (w : ι → ℕ) (hw : ∀ i, b i ∈ FreeBasis.quotPart L ℓ (w i)) :
    ∃ g : ι → S, (∀ i, H (w i) (g i)) ∧
      (∀ i, Ideal.Quotient.mk (generated ℓ Finset.univ) (g i) = b i) ∧
      FreeBasis K H n w ℓ g ∧
      (1 - seriesT ^ n) ^ Fintype.card σ * hilbSeries L = ofPoly (numPolyZ w) ∧
      (∀ q, (numPoly w).coeff q = Module.finrank K (FreeBasis.quotPart L ℓ q)) ∧
      (numPoly w).eval 1 = Fintype.card ι := by
  let I := generated ℓ Finset.univ
  let p := Ideal.Quotient.mkₐ K I
  have h (i : ι) : ∃ x : S, H (w i) x ∧ p x = b i := hw i
  choose g hg he using h
  have hm (c : ι → K) :
      p (∑ i, algebraMap K S (c i) * g i) = ∑ i, c i • b i := by
    simp only [map_sum, ← Algebra.smul_def,map_smul,he]
  have hi : Independent (algebraMap K S) ℓ g := by
    intro c h
    apply Fintype.linearIndependent_iff.mp b.linearIndependent
    rw [←hm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hspan (x : S) : ∃ c : ι → K, x - ∑ i, algebraMap K S (c i) * g i ∈ I := by
    refine ⟨fun i => b.repr (p x) i,?_⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change p _ = 0
    rw [map_sub,hm,b.sum_repr,sub_self]
  have hb : FreeBasis K H n w ℓ g :=
    ⟨hs.pos,hs.degree,hg,independent_of_regular hc hi,
      span_of_residue L hs.pos hs.degree hg hspan⟩
  exact ⟨g,hg,he,hb,hb.hilbSeries_mul_denom L,
    hb.numPoly_coeff_eq_quotient_finrank L hi hspan,numPoly_eval_one w⟩

end Generic

end
end PhaseTwo.ManuscriptDegrees
