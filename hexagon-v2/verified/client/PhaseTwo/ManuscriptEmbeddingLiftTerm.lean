import PhaseTwo.ManuscriptEmbeddingLiftDouble

/-!
# Extension of the coefficients on the open double flag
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
variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : G.Point K → V}

variable {a : F.P} {Z : G.Point K → G.Point K → V}

theorem Pairing.term (b : Pairing q ρ r s) (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hc : F.T.SelfCentralizing) (hd : d.NoDouble) (x z : A) (v : V) :
    Admits q ρ (fun g u => (g.eval x * u.eval z) • v) := by
  obtain ⟨n,hn⟩ := b.extend red h hc hd z
  refine ⟨n,fun m hm => ?_⟩
  obtain ⟨y,hy,he⟩ := hn m hm
  refine ⟨fun g t => (g.eval x * t.eval (G.regularL (g*q.representative.n) y)) • v,?_,?_,?_⟩
  · intro g ℓ
    refine ⟨(g.eval x * ℓ v) • G.regularL (g*q.representative.n) y,
      Submodule.smul_mem _ _ (d.inducedSpace_stable _ _ _ hy),fun t => ?_⟩
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  · intro t
    refine ⟨v ⊗ₜ[K] (x * G.σ (G.biaction (q.representative.n,t) y)),fun g => ?_⟩
    dsimp only
    rw [slice_simple,AlgHom.toLinearMap_apply,map_mul g.eval,←Point.inv_eval,
      ←G.regular_apply _ g⁻¹,G.biaction_regular,←G.regular_apply _ t,
      G.regular_left,mul_inv_rev,G.regular_apply]
  · intro g u hu
    rw [←G.regular_apply _ (g*_*u),G.regular_left,inv_mul_cancel_left,G.regular_apply,he u hu]

def onCell (q : d.SectionData) (f : G.Point K → V) (g u : G.Point K) : V :=
  f (g * q.representative.n * u * q.representative.n)

theorem Pairing.cells (b : Pairing q ρ r s) (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hc : F.T.SelfCentralizing) (hd : d.NoDouble) (hf : Regular f) :
    Admits q ρ (onCell q f) := by
  obtain ⟨S,hS⟩ := hf.expand
  change Admits q ρ (fun g u => f (g * q.representative.n * u * q.representative.n))
  simp_rw [hS]
  apply Admits.sum
  intro i
  obtain ⟨T,hT⟩ := TensorProduct.exists_finset (G.Δ i.2)
  let n := q.representative.n
  have ht (g u : G.Point K) :
      (g * q.representative.n * u * q.representative.n).eval i.2 • i.1 =
      ∑ j ∈ T, (g.eval j.1 * u.eval (G.diagonal n j.2)) • i.1 := by
    rw [mul_assoc,mul_assoc,Point.mul_eval,hT,map_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.TensorProduct.productMap_apply_tmul,G.diagonal_biaction,
      ←G.regular_apply _ u,G.biaction_regular,show n⁻¹ = n from q.representative.inv,
      mul_assoc,G.regular_apply]
  simp_rw [ht]
  exact Admits.sum T _ (fun j => b.term red h hc hd j.1 (G.diagonal n j.2) i.1)

end
end PhaseTwo.ManuscriptEmbedding.Lift
