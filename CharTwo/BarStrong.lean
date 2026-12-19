import CharTwo.BarStrongOperator
import CharTwo.VertexHeightResidue

/-!
# Strong F-regularity under a positive filtration
A homogeneous residue pairing gives complementary module shifts.
Together with the verified lifting of a Frobenius splitting this
transfers strong F-regularity from the associated graded algebra.
No grading on the filtered ring or bound on the shifts is needed.
-/
noncomputable section
namespace CharTwo.Vertex.Transfer.Height

open Free Regular MvPolynomial FRegular
set_option autoImplicit false

variable {I σ B K C R : Type} [Field K] [CommRing C] [CommRing R] [Algebra K C] [Algebra K R]
  {J : Increasing K R} {H : ℤ → C → Prop}

variable (E : Height K J H) (G : Grading (algebraMap K C) H)
  [IsDomain C] [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K C]

include E G in
theorem split_of_symbol (hc : Free.Connected K H) (hs : Free.ResiduePairing K H)
    {x : R} {z : C} {e n : ℕ} {f : C →+ C} (hx : E.A.Rep n z x)
    (hf : FLinear e f) (hz : f z = 1) : ∃ t : R →+ R, FLinear e t ∧ t x = 1 := by
  classical
  let := Associated.domain E.equiv E.bottom
  let := CharP.of_ringHom_of_ne_zero (algebraMap K C) 2 (by decide)
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  obtain ⟨d,σ,hσ,r,hr⟩ := system_exists G hc
  obtain ⟨chain,N,ht⟩ := hs d σ r hr
  let := hr.finite_residue
  obtain ⟨B,hB,g,w,_,hg,hi,hsp⟩ := bounded_residue G (G.top_of_pairing_at ht)
  have hspan := span_of_residue G hr.pos hr.degree hg hsp
  have hind := independent_of_regular chain hi
  obtain ⟨τ,hτ⟩ := complementary G hg hi hsp ht
  obtain ⟨j,hj⟩ := zero_weight G hr.degree hg hspan
  have hw : Symmetric w := by
    refine ⟨τ j,τ,fun i => ?_⟩
    have := hτ j
    rw [hτ i]
    omega
  choose s hs' using fun i => E.representative (hr.degree i)
  choose u hu using fun i => E.representative (hg i)
  have U : E.Lifts d w r g s u := ⟨hs',hu⟩
  exact U.lift_split (U.coarse G hr.pos hr.degree hg hind hspan) hind hspan hw G hx hf hz

include E G in
/-- Strong F-regularity of the associated graded domain implies strong
F-regularity of the filtered ring under a homogeneous residue pairing. -/
theorem strong (hc : Free.Connected K H) (hs : Free.ResiduePairing K H)
    (h : FRegular.Strong C) : FRegular.Strong R := by
  intro x hx
  obtain ⟨n,z,hz,he⟩ := E.leading_exists hx
  obtain ⟨e,f,hf,h1⟩ := h z hz
  exact ⟨e,E.split_of_symbol G hc hs he hf h1⟩

end CharTwo.Vertex.Transfer.Height
