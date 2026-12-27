import PhaseTwo.ManuscriptEmbeddingChartGaussian

/-!
# Finite Gaussian spaces in a finitely generated function field
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [IsAlgClosed K] [CharP K 2]

omit [IsAlgClosed K] [CharP K 2] in
theorem enlarge (T : Subalgebra K E) [Algebra.FiniteType K T]
    (M : Submodule K E) (hm : M.FG) :
    ∃ N : Submodule K E, N.FG ∧ (1 : E) ∈ N ∧ M ≤ N ∧ T ≤ Algebra.adjoin K (N : Set E) := by
  obtain ⟨s,hs⟩ := (Subalgebra.fg_iff_finiteType T).mpr inferInstance
  let S := insert 1 (s : Set E)
  let U := Submodule.span K S
  refine ⟨M ⊔ U,hm.sup (Submodule.fg_span ((Finset.finite_toSet s).insert _)),
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert 1 _)),le_sup_left,?_⟩
  rw [←hs]
  exact Algebra.adjoin_mono fun x hx =>
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert_of_mem 1 hx))

attribute [local instance] FractionRing.liftAlgebra

theorem enlarge_gaussian (T : Subalgebra K E) [IsFractionRing T E] [Algebra.FiniteType K T]
    (M : Submodule K E) (hm : M.FG) :
    ∃ L : Submodule K E, L.FG ∧ M ≤ L ∧ Gaussian L := by
  obtain ⟨N,hn,h1,hM,hg⟩ := enlarge T M hm
  let J := FractionRing (Polynomial E)
  let f := IsScalarTower.toAlgHom K (Polynomial E) J
  have hd (z : J) : ∃ p q, z = f p / f q := by
    obtain ⟨p,q,_,he⟩ := IsFractionRing.div_surjective (Polynomial E) z
    exact ⟨p,q,he.symm⟩
  obtain ⟨L,hl,he,hL⟩ := gaussian_cone f N (IsFractionRing.injective _ _) hd hn h1 hg
  exact ⟨L,hl,hM.trans he,hL⟩

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
