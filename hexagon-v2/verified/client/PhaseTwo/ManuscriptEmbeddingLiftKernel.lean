import PhaseTwo.ManuscriptEmbeddingLiftColumns

/-!
# The determinant of the normalized diagonal and its covariance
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


open CharTwo.Bar.FiniteGroup
variable {l : ℕ}
omit [Algebra.FiniteType K A] in
theorem Pairing.diagonal_extension (b : Pairing q ρ r s) (m : ℕ) :
    Extension q (m • ρ) (onCell q (fun _ => (1 : K))) (diagonal q r m) := by
  refine ⟨b.diagonal_right _,fun t => ?_,fun g u hu => ?_⟩
  · refine ⟨(1:K) ⊗ₜ[K] G.σ (G.biaction (q.representative.n,t) (r^m)),fun g => ?_⟩
    dsimp only [diagonal]
    rw [slice_simple,AlgHom.toLinearMap_apply,smul_eq_mul,mul_one,←Point.inv_eval,
      ←G.regular_apply _ g⁻¹,G.biaction_regular,←G.regular_apply _ t,
      G.regular_left,mul_inv_rev,G.regular_apply]
  rw [diagonal,←G.regular_apply,G.regular_left,inv_mul_cancel_left,
      G.regular_apply,map_pow,at_upper b.minor u hu,one_pow]
  rfl

omit [Algebra.FiniteType K A] in
theorem Pairing.positive (b : Pairing q ρ r s) (m : ℕ) (L : Nodes d (m • ρ) l) : 0 < l := by
  by_contra hl
  have h₀ := L.detect (section_pow (b.minor.induced q.separates) m)
    (fun i => (hl (Nat.zero_lt_of_lt i.isLt)).elim)
  have he := congrArg G.ε h₀
  rw [map_pow,b.minor.norm,one_pow,map_zero] at he
  exact one_ne_zero he

theorem Pairing.diagonal_det (b : Pairing q ρ r s) (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hc : F.T.SelfCentralizing) (e : ℕ) (L : Nodes d (index e • ρ) l) :
    (table (diagonal q r (index e)) L.u).det ≠ 0 := by
  obtain ⟨c,_,he⟩ := b.opposite
  have hm : (Matrix.of fun i j => kernel s (index e) (L.u i) (L.u j)) =
      c^index e • table (diagonal q r (index e)) L.u := by
    ext i j
    change (L.u j).eval (G.regularL (L.u i) (s^index e)) =
      c^index e • (L.u j).eval (G.regularL (L.u i * q.representative.n) (r^index e))
    rw [he,smul_pow,map_smul,map_smul,map_mul,mul_apply_eq_comp,
      G.regularL_apply q.representative.n,←map_pow (Arc.leftPull _)]
    rfl
  intro hz
  apply b.det red h hc e L
  rw [hm,Matrix.det_smul,hz,mul_zero]

theorem Pairing.change_one (b : Pairing q ρ r s) (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hc : F.T.SelfCentralizing) (e : ℕ) (L : Nodes d (index e • ρ) l) (g : G.Point K) :
    (L.changeMatrix g).det ^ 2 = 1 := by
  have hz := b.diagonal_extension (index e)
  have hh := L.change g (hz.left (b.fixed _) h (fun _ _ => rfl)) hz.right
  have he : table (diagonal q r (index e)) (fun i => g * L.u i) =
      table (diagonal q r (index e)) L.u := by
    ext i j
    exact hz.translate g LinearMap.id (fun _ => rfl) (L.u i) (L.u j)
  apply mul_right_cancel₀ (b.diagonal_det red h hc e L)
  rw [he,smul_eq_mul] at hh
  rw [one_mul,←hh]

end
end PhaseTwo.ManuscriptEmbedding.Lift
