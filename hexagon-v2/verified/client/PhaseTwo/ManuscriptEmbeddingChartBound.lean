import PhaseTwo.ManuscriptEmbeddingChartNormalization

/-!
# A finite-dimensional bound on the linear terms in the normalized cone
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

def linearPart (U : Subalgebra K J) : Submodule K E :=
  U.toSubmodule.comap (sectionMap f)

theorem bound (hf : Function.Injective f) (hm : M.FG)
    (U : Subalgebra K J) {a : J} (ha : a ≠ 0)
    (hc : ∀ x ∈ U, a*x ∈ cone f M) : (linearPart f U).FG := by
  obtain ⟨p,hp,_⟩ := cone_coeff f M (y := a) (by simpa only [mul_one] using hc 1 U.one_mem)
  obtain ⟨i,hi⟩ : ∃ i, p.coeff i ≠ 0 := by
    by_contra! h0
    have : p = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun i => (h0 i).trans
      (Polynomial.coeff_zero i).symm)
    exact ha (hp.symm.trans (by rw [this,map_zero]))
  let D := M^(i+1)
  have hd : D.FG := hm.pow _
  let := Module.Finite.iff_fg.mpr hd
  let l := (LinearMap.mul K E (p.coeff i)).comp (linearPart f U).subtype
  have hl (x : linearPart f U) : l x ∈ D := by
    obtain ⟨q,hq,hq'⟩ := cone_coeff f M (hc _ x.property)
    rw [sectionMap_apply,←hp,←map_mul] at hq
    have he := hq' (i+1)
    rw [hf hq,←mul_assoc,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C] at he
    exact he
  refine Module.Finite.iff_fg.mp (Module.Finite.of_injective (l.codRestrict D hl) ?_)
  intro x y he
  exact Subtype.ext (mul_left_cancel₀ hi (congrArg Subtype.val he))

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
