import PhaseTwo.ManuscriptLateMixedStable

/-! # Corollary 12.5, trace-dual bases after base change -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

open CharTwo.Vertex CharTwo.Vertex.Injective
attribute [local instance] tensor_finiteType
variable {D E T ι : Type} [CommRing D] [CommRing E] [Algebra D E] [Fintype ι]
    [CommRing T] [Algebra D T]

theorem dual [DecidableEq ι] (b : Module.Basis ι D E) (c : ι → E) (p : E →ₗ[D] D)
    (h : ∀ i j, p (b i * c j) = if i = j then 1 else 0) :
    Function.Bijective (Coind.adjoint (A := E) p) := by
  constructor
  · intro x y hxy
    apply b.repr.injective
    ext j
    have he : p.comp (LinearMap.mulRight D (c j)) = b.coord j := by
      apply b.ext
      intro i
      change p (b i * c j) = _
      rw [h,Module.Basis.coord_apply,Module.Basis.repr_self_apply]
    have hm := DFunLike.congr_fun (congrArg Coind.lin hxy) (c j)
    change p (c j * x) = p (c j * y) at hm
    rw [mul_comm,mul_comm (c j) y] at hm
    change b.coord j x = b.coord j y
    rw [← he]
    exact hm
  intro f
  refine ⟨∑ i, f (b i) • c i,?_⟩
  apply b.ext (f₂ := f.lin)
  intro j
  change p (b j * ∑ i, f (b i) • c i) = f (b j)
  rw [Finset.mul_sum,map_sum]
  simp only [mul_smul_comm,map_smul,h,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp

theorem trace_base_change (b : Module.Basis ι D E) (p : E →ₗ[D] D)
    (hp : Function.Bijective (Coind.adjoint (A := E) p))
    (ht : Gorenstein T) : Gorenstein (T ⊗[D] E) := by
  classical
  choose c hc using fun j => hp.2 (b.coord j)
  let q := (Algebra.TensorProduct.rid D T T).toLinearMap.comp (p.baseChange T)
  have hq : Function.Bijective (Coind.adjoint (A := T ⊗[D] E) q) := by
    apply dual (b.baseChange T) (fun j => (1 : T) ⊗ₜ[D] c j)
    intro i j
    have h := DFunLike.congr_fun (congrArg Coind.lin (hc j)) (b i)
    change p (b i * c j) = b.coord j (b i) at h
    rw [Module.Basis.coord_apply,Module.Basis.repr_self_apply] at h
    rw [Module.Basis.baseChange_apply,tmul_mul_tmul,one_mul]
    change Algebra.TensorProduct.rid D T T (p.baseChange T (_ ⊗ₜ[D] _)) = _
    rw [LinearMap.baseChange_tmul,Algebra.TensorProduct.rid_tmul,h]
    split <;> simp
  obtain ⟨hn,n,hu⟩ := ht
  let := Module.Finite.of_basis (b.baseChange T)
  exact ⟨IsNoetherianRing.of_finite T _,n,Injective.equiv
    (LinearEquiv.ofBijective _ hq) (Coind.bound (b.baseChange T) hu)⟩

end
end PhaseTwo.ManuscriptLate.Mixed
