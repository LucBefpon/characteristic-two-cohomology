import PhaseTwo.ParityLeviRestriction

/-!
# Transfer of the contraction obstruction from a geometric Levi

A regular singular-vector test on the Levi extends, after clearing a
single denominator, to a regular test on the full group. Its test point
is literally the image of the original threefold-valued involution.
-/
namespace PhaseTwo.Parity
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open CharTwo.ExtensionA204.ChowObstruction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {M : AffineGroup K B} {ι : M.Hom G}
    {F : Type} [Field F] [Algebra K F] {a b : F}

theorem Test.extend_levis (h : Test M a b) (redM : M.Reductive) (redG : G.Reductive)
    (hι : IsLevi ι) : ∃ h' : Test G a b, h'.x = ι.point h.x := by
  obtain ⟨hc,r,T,hT⟩ := hι
  let := G.finite_lie
  obtain ⟨η,hr,_⟩ := T.regular_line_exists T.local_split
  obtain ⟨z,d,hz⟩ := Levi.extend_family hc hT η (Sum.elim h.u h.v)
  let s := z ∘ Sum.inl
  let t := z ∘ Sum.inr
  have hs (i) : Levi.Extends ι T η (h.u i) (s i) d := hz (Sum.inl i)
  have ht (i) : Levi.Extends ι T η (h.v i) (t i) d := hz (Sum.inr i)
  refine ⟨⟨ι.point h.x,?_,s,t,Levi.extend_quad redM redG hc hT hr hs ht h.singular,?_,?_⟩,rfl⟩
  · rw [← map_pow,h.involution,map_one]
  · exact fun i => ((hs i).at_point redM h.x).trans (h.transverse i)
  exact ((ht 0).at_point redM h.x).trans h.regular

theorem rational_test_of_levi (redM : M.Reductive) (redG : G.Reductive)
    (hι : IsLevi ι) (h : RationalTest M) : Nonempty (RationalTest G) :=
  (h.extend_levis redM redG hι).nonempty

theorem not_stably_isomorphic_of_levi (redM : M.Reductive) (redG : G.Reductive)
    (hι : IsLevi ι) (h : RationalTest M) : ¬ StableAbstractVarietyIso K G := by
  obtain ⟨h'⟩ := rational_test_of_levi redM redG hι h
  exact not_stably_isomorphic h'

theorem not_isomorphic_of_levi (redM : M.Reductive) (redG : G.Reductive)
    (hι : IsLevi ι) (h : RationalTest M) : ¬ AbstractVarietyIso K G := by
  obtain ⟨h'⟩ := rational_test_of_levi redM redG hι h
  exact not_isomorphic h'

end
end PhaseTwo.Parity
