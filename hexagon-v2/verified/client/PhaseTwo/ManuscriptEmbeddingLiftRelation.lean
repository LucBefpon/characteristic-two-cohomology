import PhaseTwo.ManuscriptEmbeddingLiftTrace

/-!
# Relations among the columns of the flag diagonal
-/
namespace PhaseTwo.ManuscriptEmbedding.Lift
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular CharTwo.Symbol CharTwo.Highest
open _root_.PhaseTwo.ManuscriptProduct
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {q : d.SectionData} {ρ : F.P} {r s z x : A}


theorem Pairing.relation (b : Pairing q ρ r s) (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hc : F.T.SelfCentralizing) {ι : Type} [Fintype ι] (e : ℕ) (g : ι → G.Point K)
    (x : ι → A) (hx : ∀ i, x i ∈ d.inducedSpace (index e • ρ))
    (he : ∑ i, G.regularL (g i) (s ^ index e) * x i = 0) :
    ∑ i, (g i).eval (x i) = 0 := by
  let := red.domain
  let := G.coordinate_char
  induction e generalizing x with
  | zero =>
    simp only [show index 0 = 0 from rfl,zero_smul] at hx
    simp only [show index 0 = 0 from rfl,pow_zero,G.regularL_apply,map_one,one_mul] at he
    rw [Finset.sum_congr rfl (fun i _ => section_constant q (hx i) (g i)),← map_sum,he,map_zero]
  | succ e ih =>
    choose y hy hp ht using fun i => b.step red h hc e (g i) (hx i)
    have ha : ∑ i, G.regularL (g i) (s ^ index e) * y i = 0 := by
      apply frobenius_inj A 2
      rw [map_zero,frobenius_def,sum_squares K]
      simp_rw [hp]
      rw [← map_sum,he,map_zero]
    rw [Finset.sum_congr rfl (fun i _ => (ht i).symm),←sum_squares K,ih y hy ha,zero_pow (by decide : 2 ≠ 0)]

end
end PhaseTwo.ManuscriptEmbedding.Lift
