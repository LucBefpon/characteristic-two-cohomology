import PhaseTwo.ManuscriptEmbeddingModelDenominators

/-!
# A highest vector meeting the conductor away from zero
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [IsDomain S] [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem lift_good (red : G.Reductive) (d : F.Data) {q : R →ₐ[K] S}
    (he : X.Equivariant Y q) (hs : Function.Surjective q)
    [Algebra.FiniteType K S] :
    ∃ (x : R) (a : F.P), d.weights.Highest X.rep.onPoints a x ∧
      q x ≠ 0 ∧ q x ∈ conductor S := by
  obtain ⟨_,z,hz,hn,hw⟩ := (stable F Y).highest red d (nonzero (K := K))
  obtain ⟨l,hl,x,hx,hf⟩ := Lift.lift_upper red d he hs (z := z)
    (fun g hg => by rw [← Y.act_rep]; exact hw.2 g hg)
  let M := ((conductor S).restrictScalars K).comap q.toLinearMap
  have ht : ∀ g ∈ d.weights.torus, ∀ y ∈ M, X.rep.onPoints g y ∈ M := by
    intro g _ y hy
    change q (X.rep.onPoints g y) ∈ conductor S
    rw [X.act_rep,← he.on_act]
    exact translate_conductor Y g hy
  have hm : x ∈ M := by
    change q x ∈ conductor S
    rw [hx]
    exact Ideal.pow_mem_of_mem _ hz _ hl
  have h : ∃ i, q ((d.split X.rep).proj i x) ≠ 0 := by
    by_contra! hall
    have hh : q x = 0 := by
      rw [← (d.split X.rep).sum_proj x,map_sum]
      exact Finset.sum_eq_zero fun i _ => hall i
    exact pow_ne_zero l hn (hx.symm.trans hh)
  obtain ⟨i,hi⟩ := h
  refine ⟨_,i,⟨(d.split X.rep).weight_proj i x,?_⟩,hi,(d.split X.rep).proj_mem ht hm i⟩
  intro u hu
  rw [X.act_rep]
  exact (mem_upperFixed ..).mp (d.upper_proj X ⟨x,(mem_upperFixed ..).mpr hf⟩ i) u hu

end
end PhaseTwo.ManuscriptEmbedding.Model
