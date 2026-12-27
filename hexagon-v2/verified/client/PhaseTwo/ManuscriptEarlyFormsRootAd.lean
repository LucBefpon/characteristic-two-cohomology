import PhaseTwo.ManuscriptEarlyFormsRootCartan

/-! # The adjoint weight expansion over the characteristic zero field -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Pointwise

open scoped TensorProduct
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ}

def ad_function (v : G.lie) : A →ₗ[K] A :=
  G.adj G.generic⁻¹ ((Algebra.linearMap K A).comp v.val.lin)

theorem ad_function_eval (v : G.lie) (x : A) (g : G.Point K) :
    g.eval (ad_function v x) = (localAd g v).val.lin x := by
  have he := G.adj_extend G.generic⁻¹ ((Algebra.linearMap K A).comp v.val.lin) g.eval
  rw [map_inv,extend_generic] at he
  have hl : g.eval.toLinearMap.comp ((Algebra.linearMap K A).comp v.val.lin) = v.val.lin := by
    ext a
    exact g.eval.commutes _
  have hg : base K g⁻¹ = g⁻¹ := Point.ext (AlgHom.ext fun _ => Algebra.algebraMap_self_apply _)
  rw [hl,← hg,G.adj_base] at he
  exact LinearMap.congr_fun he x

variable [Algebra.FiniteType K A]

theorem ad_expansion [Infinite K] (T : G.Torus r) (x : G.lie) :
    ∃ (S : Finset (Lattice r)) (v : Lattice r → G.lie),
      (∀ i ∈ S, T.Weight i (v i) ∧ v i ≠ 0) ∧ ∑ i ∈ S, v i = x := by
  classical
  let := finiteLie G
  let b := Module.finBasis K G.lie
  let p := ∑ i, b i ⊗ₜ[K] ad_function x ((jetSurjective G (b.coord i)).choose)
  have eval (g : G.Point K) : Bar.FiniteGroup.slice g.eval.toLinearMap p = localAd g x := by
    simp only [p,map_sum,Bar.FiniteGroup.slice_simple,AlgHom.toLinearMap_apply,ad_function_eval]
    refine Eq.trans (Finset.sum_congr rfl ?_) (b.sum_repr _)
    intro i _
    exact congrArg (fun u : K => u • b i)
      (LinearMap.congr_fun (jetSurjective G (b.coord i)).choose_spec (localAd g x))
  obtain ⟨S,v,hv⟩ := T.expand p
  have he (t : TorusPoints K r) : ∑ i ∈ S, (character i t : K) • v i = localAd (T.τ t) x :=
    (hv S (Finset.Subset.refl _) t).trans (eval _)
  refine ⟨S.filter (fun i => v i ≠ 0), v, fun i hi => ⟨fun u => ?_,(Finset.mem_filter.mp hi).2⟩, ?_⟩
  · apply coefficient_eq (K := K) S (fun j => localAd (T.τ u) (v j))
      (fun j => (character j u : K) • v j) _ i (Finset.mem_filter.mp hi).1
    intro t
    calc
      _ = localAd (T.τ u) (∑ j ∈ S, (character j t : K) • v j) := by
        simp only [map_sum,map_smul]
      _ = localAd (T.τ (u*t)) x := by rw [he, map_mul, localAd_mul]
      _ = _ := by
        rw [← he, mul_comm u]
        exact Finset.sum_congr rfl fun j _ => by rw [character_mul, Units.val_mul, mul_smul]
  · rw [Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hn => by
      by_contra hz
      exact hn (Finset.mem_filter.mpr ⟨hi,hz⟩))]
    simpa only [character_one, Units.val_one, one_smul, map_one, localAd_one] using he 1

end
end PhaseTwo.Manuscript.Forms
