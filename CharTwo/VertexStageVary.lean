import CharTwo.VertexStageRegular

/-!
# Substitution in regular families

A family of linear operators regular on each fixed input takes regular
inputs to regular outputs. This applies to multiplication, the group
action on the ring and its inverse.
-/
namespace CharTwo.Canonical.Stage.Regular
noncomputable section
open AffineGroup Bar.FiniteGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K A M N R : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [CommRing R] [Algebra K R] {f : G.Point K → M}

theorem scale (hf : Regular f) (a : A) : Regular (fun g => g.eval a • f g) := by
  obtain ⟨t,ht⟩ := hf
  simp only [←ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simpa only [map_add,smul_add] using hu.add hv
  | tmul x b =>
    refine ⟨x ⊗ₜ[K] (a*b),fun g => ?_⟩
    simp only [slice_simple,←mul_smul]
    exact congrArg (· • x) (map_mul g.eval a b)

theorem vary (hf : Regular f) (T : G.Point K → M →ₗ[K] N)
    (hT : ∀ x, Regular (fun g => T g x)) : Regular (fun g => T g (f g)) := by
  obtain ⟨t,ht⟩ := hf
  simp only [←ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simpa only [map_add] using hu.add hv
  | tmul x b =>
    refine ((hT x).scale b).congr fun g => ?_
    rw [slice_simple,map_smul]
    rfl

theorem inverse (hf : Regular f) : Regular (fun g : G.Point K => f g⁻¹) := by
  obtain ⟨t,ht⟩ := hf
  simp only [←ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simpa only [map_add] using hu.add hv
  | tmul x b =>
    refine ⟨x ⊗ₜ[K] G.σ b,fun g => ?_⟩
    simp only [slice_simple]
    exact congrArg (· • x) (Point.inv_eval g b).symm

theorem smul [Module R M] [IsScalarTower K R M] {r : G.Point K → R}
    (hr : Regular r) (hf : Regular f) : Regular (fun g => r g • f g) :=
  hf.vary (fun g => r g • (LinearMap.id : Module.End K M))
    (fun x => hr.map ((LinearMap.toSpanSingleton R M x).restrictScalars K))

theorem orbit (V : G.Representation M) (x : M) :
    Regular (fun g => Representation.onPoints V g x) := ⟨V.coact x,fun _ => rfl⟩

theorem ring (X : G.AlgebraAction R) (x : R) : Regular (fun g => X.act g x) :=
  (orbit X.rep x).congr fun g => X.act_rep g x

theorem ring_apply (X : G.AlgebraAction R) {x : G.Point K → R} (hx : Regular x) :
    Regular (fun g => X.act g (x g)) :=
  hx.vary (fun g => (X.act g).toLinearMap) (ring X)

end
end CharTwo.Canonical.Stage.Regular
