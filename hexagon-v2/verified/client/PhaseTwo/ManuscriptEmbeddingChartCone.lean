import PhaseTwo.ManuscriptEmbeddingChartGauss
import PhaseTwo.ManuscriptEmbeddingModelDenominators

/-!
# The homogeneous coordinate domain of a finite system of rational functions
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

variable {J : Type} [Field J] [Algebra K J] (f : Polynomial E →ₐ[K] J)
    (M : Submodule K E)

def sectionMap : E →ₗ[K] J :=
  (f Polynomial.X) • (f.comp Polynomial.CAlgHom).toLinearMap

theorem sectionMap_apply (x : E) : sectionMap f x = f (Polynomial.C x * Polynomial.X) := by
  rw [sectionMap,LinearMap.smul_apply,smul_eq_mul,mul_comm,map_mul]
  rfl

def cone : Subalgebra K J := Algebra.adjoin K ((M.map (sectionMap f)) : Set J)

theorem cone_mem {x : E} (hx : x ∈ M) : sectionMap f x ∈ cone f M :=
  Algebra.subset_adjoin ⟨x,hx,rfl⟩

theorem cone_finite (h : M.FG) : Algebra.FiniteType K (cone f M) := by
  obtain ⟨s,hs⟩ := h.map (sectionMap f)
  rw [←Subalgebra.fg_iff_finiteType,cone,←hs,Algebra.adjoin_span]
  exact Subalgebra.fg_adjoin_finset _

theorem cone_coeff {y : J} (h : y ∈ cone f M) :
    ∃ p : Polynomial E, f p = y ∧ ∀ i, p.coeff i ∈ M ^ i := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u,hu,rfl⟩ := hx
    refine ⟨_,(sectionMap_apply f u).symm,fun i => ?_⟩
    rw [← pow_one (Polynomial.X : Polynomial E),Polynomial.coeff_C_mul_X_pow]
    split
    · subst i; rwa [pow_one]
    · exact Submodule.zero_mem _
  | algebraMap r =>
    refine ⟨_,f.commutes r,fun i => ?_⟩
    rw [Polynomial.algebraMap_apply,Polynomial.coeff_C]
    split
    · subst i;rw [pow_zero]; exact Submodule.mem_one.mpr ⟨_,rfl⟩
    · exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨p,rfl,hp⟩ := hx
    obtain ⟨q,rfl,hq⟩ := hy
    exact ⟨_,map_add f p q,fun i => by rw [Polynomial.coeff_add]; exact Submodule.add_mem _ (hp i) (hq i)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p,rfl,hp⟩ := hx
    obtain ⟨q,rfl,hq⟩ := hy
    refine ⟨_,map_mul f p q,fun i => ?_⟩
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun ij hij => ?_
    have e := Finset.mem_antidiagonal.mp hij
    rw [← e,pow_add]
    exact Submodule.mul_mem_mul (hp _) (hq _)

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
