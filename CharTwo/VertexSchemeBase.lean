import CharTwo.VertexSchemeWeight
import CharTwo.VertexRationalExact

/-!
# Arbitrary base change for subgroup eigenspaces

This includes invariants. Testing a scalar extension uses points over
all further algebras and specializes to ground field points only for
the descent argument.
-/
namespace CharTwo.AffineGroup.Representation
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A M N S : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} (V : G.Representation M)

theorem onTest_base (g : G.Point K) (s : S) (x : M) :
    V.onTest S (base S g) (s ⊗ₜ[K] x) = s ⊗ₜ[K] V.onPoints g x := by
  rw [onTest_tmul]
  change _ = s ⊗ₜ[K] Bar.FiniteGroup.slice g.eval.toLinearMap (V.coact x)
  generalize V.coact x = t
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => simp only [map_add,smul_add,TensorProduct.tmul_add,ht,hr]
  | tmul n a =>
    rw [specialize_tmul,Bar.FiniteGroup.slice_simple,TensorProduct.tmul_smul,
      TensorProduct.smul_tmul',TensorProduct.smul_tmul',smul_eq_mul,Algebra.smul_def]
    exact congrArg (· ⊗ₜ[K] n) (mul_comm s (algebraMap K S (g.eval a)))

theorem onTest_base_slice (g : G.Point K) (ξ : S →ₗ[K] K) (x : S ⊗[K] M) :
    slice ξ (V.onTest S (base S g) x) = V.onPoints g (slice ξ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s m => rw [onTest_base,slice_tmul,slice_tmul,map_smul]

theorem in_base_range {f : N →ₗ[K] M} (hf : Function.Injective f) (x : S ⊗[K] M) :
    x ∈ (f.baseChange S).range ↔ ∀ ξ : S →ₗ[K] K, slice ξ x ∈ f.range := by
  constructor
  · rintro ⟨y,rfl⟩ ξ
    exact ⟨slice ξ y,slice_natural ξ f y⟩
  intro h
  obtain ⟨r,hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨r.baseChange S x,slice_ext fun ξ => ?_⟩
  change slice ξ (f.lTensor S (r.lTensor S x)) = _
  rw [←slice_natural,←slice_natural]
  obtain ⟨y,hy⟩ := h ξ
  rw [←hy]
  exact congrArg f (LinearMap.congr_fun hr y)

variable (H : Subgroup (G.Point K)) (c : Hull.Coord H)

def EigenOver (x : S ⊗[K] M) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (e : S →ₐ[K] R) (g : (Hull.scheme H).Point R),
    V.onTest R ((Hull.incl H).point g) (TensorProduct.map e.toLinearMap LinearMap.id x) =
      g.eval c • TensorProduct.map e.toLinearMap LinearMap.id x

theorem eigenOver_slice (x : S ⊗[K] M) (h : EigenOver V H c x) (ξ : S →ₗ[K] K)
    (g : G.Point K) (hg : g ∈ H) :
    V.onPoints g (slice ξ x) = (Hull.member H hg).eval c • slice ξ x := by
  have he := h S (AlgHom.id K S) (base S (Hull.member H hg))
  have hm : TensorProduct.map (AlgHom.id K S).toLinearMap LinearMap.id x = x := by
    clear h he
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy]
    | tmul s m => rfl
  rw [hm] at he
  change V.onTest S (base S g) x = algebraMap K S ((Hull.member H hg).eval c) • x at he
  rw [←V.onTest_base_slice,he,IsScalarTower.algebraMap_smul,map_smul]

theorem eigenOver_iff (hc : G.Closed (H : Set (G.Point K))) {f : N →ₗ[K] M}
    (hf : Function.Injective f)
    (he : ∀ m, m ∈ f.range ↔ ∀ (g : G.Point K) (hg : g ∈ H),
      V.onPoints g m = (Hull.member H hg).eval c • m) (x : S ⊗[K] M) :
    x ∈ (f.baseChange S).range ↔ EigenOver V H c x := by
  constructor
  · rintro ⟨y,rfl⟩ R _ _ e g
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add,smul_add,hy,hz]
    | tmul s n =>
      have hm := (eigen_iff_test H V c (f n)).mp ((eigen_iff_ground H V hc c _).mpr
        ((he _).mp (LinearMap.mem_range_self f n))) R g
      rw [onTest_tmul,one_smul] at hm
      rw [LinearMap.baseChange_tmul,TensorProduct.map_tmul,LinearMap.id_apply,onTest_tmul,hm,
        TensorProduct.smul_tmul',TensorProduct.smul_tmul',smul_eq_mul,smul_eq_mul,mul_comm]
  intro h
  exact (in_base_range hf x).mpr (fun ξ => (he _).mpr (eigenOver_slice V H c x h ξ))

end
end CharTwo.AffineGroup.Representation
