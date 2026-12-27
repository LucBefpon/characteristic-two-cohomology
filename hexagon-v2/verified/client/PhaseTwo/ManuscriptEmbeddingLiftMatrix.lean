import PhaseTwo.ManuscriptEmbeddingLiftRelation
import PhaseTwo.ManuscriptEmbeddingLiftSections

/-!
# A nonzero evaluation determinant on the double flag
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


def kernel (s : A) (m : ℕ) (g h : G.Point K) : K := h.eval (G.regularL g (s ^ m))

structure Nodes (d : F.Data) (a : F.P) (l : ℕ) where
  u : Fin l → G.Point K
  b : Module.Basis (Fin l) K (Module.Dual K (d.inducedSpace a))
  at_node : ∀ i (x : d.inducedSpace a), b i x = (u i).eval x

variable {a : F.P} {l : ℕ}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Nodes.detect (L : Nodes d a l) (hx : x ∈ d.inducedSpace a)
    (he : ∀ i, (L.u i).eval x = 0) : x = 0 := by
  have h : ∀ f : Module.Dual K (d.inducedSpace a), f ⟨x,hx⟩ = 0 := by
    intro f
    rw [← L.b.sum_repr f,LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [LinearMap.smul_apply,L.at_node,he i,smul_zero]
  have hv := Module.forall_dual_apply_eq_zero_iff _ _ |>.mp h
  exact congrArg Subtype.val hv

omit [CharP K 2] in
theorem nodes (q : d.SectionData) (a : F.P) : ∃ l : ℕ, Nonempty (Nodes d a l) := by
  let D := d.inducedSpace a
  let := inducedSpace_finite q.big (q.parameters.contracts q.positive)
    q.representative (q.opposes.reverses q.representative) a
  let e (g : G.Point K) : Module.Dual K D := g.eval.toLinearMap.comp D.subtype
  have he : Submodule.span K (Set.range e) = ⊤ := by
    apply Rank.span_evaluations
    intro x hx
    exact Subtype.ext (q.separates fun g => (hx g).trans (map_zero g.eval).symm)
  obtain ⟨g,b,hb⟩ := Jacobson.basis_of_span e he rfl
  exact ⟨_,⟨g,b,fun i x => by rw [hb];rfl⟩⟩

theorem Pairing.det (b : Pairing q ρ r s) (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hc : F.T.SelfCentralizing) (e : ℕ) (L : Nodes d (index e • ρ) l) :
    (Matrix.of fun i j => kernel s (index e) (L.u i) (L.u j)).det ≠ 0 := by
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_row_iff_isUnit.mp
  refine Fintype.linearIndependent_iff.mpr fun c he => ?_
  let v (i : Fin l) := G.regularL (L.u i) (s ^ index e)
  have hm : ∑ i, c i • v i = 0 := by
    refine L.detect (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (d.inducedSpace_stable _ _ _ (section_pow b.section (index e)))) fun j => ?_
    rw [map_sum]
    simp_rw [map_smul]
    have hh := congrFun he j
    rw [Finset.sum_apply] at hh
    exact hh
  apply Fintype.linearIndependent_iff.mp L.b.linearIndependent c
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply,L.at_node]
  have h₁ := b.relation red h hc e L.u (fun i => c i • x.val)
    (fun i => Submodule.smul_mem _ _ x.property) (by
      simp_rw [mul_smul_comm,←smul_mul_assoc]
      rw [←Finset.sum_mul,hm,zero_mul])
  simpa only [map_smul,LinearMap.zero_apply] using h₁

end
end PhaseTwo.ManuscriptEmbedding.Lift
