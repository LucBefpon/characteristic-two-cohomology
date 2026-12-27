import PhaseTwo.HeightTransport

/-! # Specializing the transported coaction over a test algebra -/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {T : Type} [CommRing T] [Algebra L T] [Algebra K T] [IsScalarTower K L T]
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
  {e : R →+* S} (h : Scalar.Extends K L e)
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
  (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))

def pointOver (g : L →ₐ[K] T) (p : (G.extendField L).Point T) : L ⊗[K] A →ₐ[K] T :=
  productMap g (G.restrictPoint L T p).eval

theorem pointOver_tmul (g : L →ₐ[K] T) (p : (G.extendField L).Point T) (c : L) (a : A) :
    pointOver g p (c ⊗ₜ[K] a) = g c * p.eval ((1 : L) ⊗ₜ[K] a) := by
  rw [pointOver,productMap_apply_tmul,restrictPoint_eval]

theorem pointOver_scalar (g : L →ₐ[K] T) (p : (G.extendField L).Point T) (c : L) :
    pointOver g p (algebraMap L (L ⊗[K] A) c) = g c := by
  change pointOver g p (c ⊗ₜ[K] (1 : A)) = _
  rw [pointOver_tmul,← Algebra.TensorProduct.one_def,map_one,mul_one]

def transportedEval (g : L →ₐ[K] T) (p : (G.extendField L).Point T) :
    S ⊗[L] (L ⊗[K] A) →+* T ⊗[L] S :=
  pairMap ((algebraMap T (T ⊗[L] S)).comp g.toRingHom) (transport h g)
    ((algebraMap T (T ⊗[L] S)).comp (pointOver g p).toRingHom)
    (transport_algebraMap h g) (fun c => congrArg (algebraMap T _) (pointOver_scalar g p c))

theorem transportedEval_tmul (g : L →ₐ[K] T) (p : (G.extendField L).Point T) (x : S)
    (a : L ⊗[K] A) :
    transportedEval h g p (x ⊗ₜ[L] a) = pointOver g p a • transport h g x := by
  unfold transportedEval
  erw [pairMap_tmul]
  rw [Algebra.smul_def,mul_comm]
  rfl

theorem transportedEval_smul (g : L →ₐ[K] T) (p : (G.extendField L).Point T)
    (c : L) (z : S ⊗[L] (L ⊗[K] A)) :
    transportedEval h g p (c • z) = g c • transportedEval h g p z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul x a =>
    rw [TensorProduct.smul_tmul',transportedEval_tmul,transportedEval_tmul,
      transport_smul,smul_comm]

theorem transportedEval_ground (g : L →ₐ[K] T) (p : (G.extendField L).Point T)
    (z : R ⊗[K] A) :
    transportedEval h g p (h.coactionMap A z) =
      Representation.specialize p.eval.toLinearMap (h.coactionMap A z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul x a =>
    rw [h.coactionMap_tmul,transportedEval_tmul,pointOver_tmul,map_one,one_mul,
      Representation.specialize_tmul]
    have hm := transport_ground h g 1 x
    rw [one_smul,map_one] at hm
    rw [hm,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rfl

include he in
theorem test_transport (g : L →ₐ[K] T) (p : (G.extendField L).Point T) (x : S) :
    Y.rep.onTest T p (transport h g x) = transportedEval h g p (Y.ρ x) := by
  obtain ⟨s,hs⟩ := h.expand x
  rw [← hs,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [transport_ground,Representation.onTest_tmul,map_smul,transportedEval_smul,
    he,transportedEval_ground]
  have hh (a) : Y.rep.coact (e a) = h.coactionMap A (X.ρ a) := he a
  rw [hh]

end
end PhaseTwo.HeightField
