import CharTwo.LocalLawCurve
import CharTwo.LocalGroup
import CharTwo.WeightSplitting
import CharTwo.ConeAction
import CharTwo.OrbitPullback

/-!
# The adjoint representation and its weight spaces

We obtain the weight expansion from the regularity of every coordinate
of the tangent orbit. No basis of root vectors is chosen.
-/

namespace CharTwo.AffineGroup
noncomputable section
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ}

/-- The differential of x ↦ g x g⁻¹. -/
def localAd (g : G.Point K) : G.lie →ₗ[K] G.lie := (conjugate g⁻¹).tangent

@[simp] theorem localAd_one (x : G.lie) : localAd (1 : G.Point K) x = x := by
  rw [localAd,inv_one,conjugate_id]
  rfl

theorem localAd_mul (g h : G.Point K) (x : G.lie) :
    localAd (g*h) x = localAd g (localAd h x) := by
  rw [localAd,mul_inv_rev,conjugate_comp]
  rfl

def localAdEquiv (g : G.Point K) : G.lie ≃ₗ[K] G.lie :=
  LinearEquiv.ofLinearMap (localAd g) (localAd g⁻¹)
    (LinearMap.ext fun x => by rw [LinearMap.comp_apply,← localAd_mul,mul_inv_cancel,
      localAd_one, LinearMap.id_apply])
    (LinearMap.ext fun x => by rw [LinearMap.comp_apply,← localAd_mul,inv_mul_cancel,
      localAd_one, LinearMap.id_apply])

/-- Weight for the left adjoint action. -/
def Torus.Weight (T : G.Torus r) (a : Lattice r) (x : G.lie) : Prop :=
  ∀ t, localAd (T.τ t) x = (character a t : K) • x

variable [CharP K 2]

theorem localAd_sq (g : G.Point K) (x : G.lie) :
    G.rsq (localAd g x) = localAd g (G.rsq x) := ((conjugate g⁻¹).tangent_sq x).symm

variable [Algebra.FiniteType K A]

theorem localAd_scaled (g : G.Point K) (c : K) (hc : c ≠ 0) :
    G.model.law.Scaled G.model.law
      ((localAdEquiv g).trans (LinearEquiv.smulOfNeZero K G.lie c hc)).toLinearMap c := by
  intro x
  change G.model.squareMap (c • localAd g x) = c • c • localAd g (G.model.squareMap x)
  rw [G.model.squareMap_smul, G.model_rsq, G.model_rsq, localAd_sq, smul_smul, sq]

theorem Hom.pullQ_eval_atVector (f : G.Hom G) (x : G.lie) (p : G.Q) :
    G.model.atVector x (f.pullQ p) = G.model.atVector (f.tangent x) p :=
  G.model.law.pull_eval G.model.law f.tangent x p

def localOrbit (x : G.lie) : G.Q →ₐ[K] A := G.adjoint.orbitAt (G.model.atVector x)

theorem localOrbit_eval (g : G.Point K) (x : G.lie) (p : G.Q) :
    g.eval (localOrbit (G := G) x p) = G.model.atVector (localAd g x) p := by
  rw [localOrbit,AlgebraAction.orbitAt_eval,G.adjoint_act,Hom.pullQ_eval_atVector]
  rfl

def localOrbitTensor (x : G.lie) : G.lie ⊗[K] A :=
  ∑ i, G.lieBasis i ⊗ₜ[K] localOrbit (G := G) x (MvPolynomial.X i)

theorem localOrbitTensor_slice (g : G.Point K) (x : G.lie) :
    Bar.FiniteGroup.slice g.eval.toLinearMap (localOrbitTensor (G := G) x) = localAd g x := by
  simp only [localOrbitTensor,map_sum,Bar.FiniteGroup.slice_simple,AlgHom.toLinearMap_apply,
    localOrbit_eval, Restricted.atVector_X]
  exact G.lieBasis.sum_repr _

theorem Torus.ad_expansion [Infinite K] (T : G.Torus r) (x : G.lie) :
    ∃ (S : Finset (Lattice r)) (v : Lattice r → G.lie),
      (∀ i ∈ S, T.Weight i (v i) ∧ v i ≠ 0) ∧ ∑ i ∈ S, v i = x := by
  classical
  obtain ⟨S,v,hv⟩ := T.expand (localOrbitTensor (G := G) x)
  have he (t : TorusPoints K r) : ∑ i ∈ S, (character i t : K) • v i = localAd (T.τ t) x :=
    (hv S (Finset.Subset.refl _) t).trans (localOrbitTensor_slice _ _)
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
end CharTwo.AffineGroup
