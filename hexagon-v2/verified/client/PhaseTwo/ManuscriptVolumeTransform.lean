import PhaseTwo.ManuscriptVolumeTangents

/-!
# Transformation laws of orbit Jacobians under the full stabilizer
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Cartier PhaseTwo.DefectGood
open scoped Matrix

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {H : Subgroup (G.Point K)} {C : Submodule K G.lie}
    [Fintype ι] {v : ι → G.lie}

theorem translate {v : ι → G.lie} (g : G.Point K) (x : ι → stationary H C) :
    G.rightPull g (jac v x) =
      (Matrix.of fun i j => field G (localAd g (v j)) (G.rightPull g (x i).val)).det := by
  change (G.rightPull g).toRingHom (jac v x) = _
  rw [jac,RingHom.map_det]
  congr 1
  ext i j
  exact Cartier.conjugate g (v j) (x i).val

theorem translate_fixed {v : ι → G.lie} {g : G.Point K} (hg : g ∈ H)
    (x : ι → stationary H C) :
    G.rightPull g (jac v x) = jac (localAd g ∘ v) x := by
  rw [translate,jac]
  congr 1
  ext i j
  change field G (localAd g (v j)) (G.rightPull g (x i).val) = _
  rw [(x i).property.1 g hg]
  rfl

theorem differentiate [CharP K 2] [Algebra.FiniteType K A]
    {t : G.lie} (ht : t ∈ C) {M : Matrix ι ι K}
    (h : Represents C v (G.model.ad t ∘ v) M)
    (x : ι → stationary H C) :
    field G t (jac v x) = M.trace • jac v x := by
  have hd : Leibniz (field G t).toAddMonoidHom := field_product t
  have he (i j) : (field G t).toAddMonoidHom (gradient (coordinates H C v) x i j) =
      (gradient (coordinates H C v) x * (algebraMap K A).mapMatrix M) i j := by
    rw [← h.action]
    change field G t (field G (v j) (x i).val) = field G (G.model.ad t (v j)) (x i).val
    rw [Cartier.bracket,(x i).property.2 _ ht,map_zero,add_zero]
  have hh := det_deriv hd _ _ he
  have h' : ((algebraMap K A).mapMatrix M).trace = algebraMap K A M.trace := by
    simp [Matrix.trace,Matrix.diag]
  rw [h',←Algebra.smul_def] at hh
  exact hh

structure Oriented [CharP K 2] [Algebra.FiniteType K A] (H : Subgroup (G.Point K)) (C : Submodule K G.lie) (v : ι → G.lie) : Prop where
  points : ∀ g ∈ H, ∃ M, Represents C v (localAd g ∘ v) M ∧ M.det = 1
  tangent : ∀ t ∈ C, ∃ M, Represents C v (G.model.ad t ∘ v) M ∧ M.trace = 0

theorem Oriented.integral [CharP K 2] [Algebra.FiniteType K A]
    (h : Oriented H C v) (x : ι → stationary H C) : jac v x ∈ stationary H C := by
  constructor
  · intro g hg
    obtain ⟨M,hM,hm⟩ := h.points g hg
    rw [translate_fixed hg,hM.det,hm,one_smul]
  intro t ht
  obtain ⟨M,hM,hm⟩ := h.tangent t ht
  rw [differentiate ht hM,hm,zero_smul]

end
end PhaseTwo.ManuscriptVolume
