import CharTwo.BarHeightAction

/-! # Tensor multiplication on a rationally stable filtered algebra -/

namespace PhaseTwo.HeightGraded
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {U : Increasing K R} {X : G.AlgebraAction R}

/-- The rational stability criterion in terms of coefficient operators. -/
def Stable (U : Increasing K R) (X : G.AlgebraAction R) : Prop :=
  ∀ (m : ℤ) (x : R), x ∈ U.space m → ∀ u : G.Dual, X.rep.action u x ∈ U.space m

/-- Induct over elementary tensors whose first factors lie in the prescribed
subspace. No separation assumption on the field points of G is needed. -/
theorem tensor_induction (P : Submodule K R) (z : R ⊗[K] A)
    (hz : ∀ u : A →ₗ[K] K, Bar.FiniteGroup.slice u z ∈ P)
    (Q : R ⊗[K] A → Prop)
    (add : ∀ x y, Q x → Q y → Q (x+y))
    (tmul : ∀ x : P, ∀ a : A, Q (x.val ⊗ₜ[K] a)) : Q z := by
  obtain ⟨p,hp⟩ := P.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr P.subtype_injective)
  let t := TensorProduct.map p (LinearMap.id (R := K) (M := A)) z
  have he : TensorProduct.map P.subtype LinearMap.id t = z := by
    apply Bar.FiniteGroup.slice_ext_right
    intro u
    rw [Bar.FiniteGroup.slice_map]
    unfold t
    rw [Bar.FiniteGroup.slice_map]
    exact congrArg P.subtype (LinearMap.congr_fun hp ⟨_,hz u⟩)
  rw [← he]
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | tmul x a => rw [TensorProduct.map_tmul]; exact tmul x a

/-- Once the entries of the two coactions lie in their respective layers,
homogeneous multiplication on entries lifts to multiplication on tensors. -/
theorem tensor_mul {D : Type} [CommRing D] [Algebra K D]
    (h : Stable U X) (p : ℤ → R →ₗ[K] D)
    (hm : ∀ (i j : ℤ) (x : U.space i) (y : U.space j),
      p (i+j) (x.val*y.val) = p i x.val * p j y.val)
    (i j : ℤ) (x : U.space i) (y : U.space j) :
    TensorProduct.map (p (i+j)) LinearMap.id (X.ρ (x.val*y.val)) =
      TensorProduct.map (p i) LinearMap.id (X.ρ x.val) *
      TensorProduct.map (p j) LinearMap.id (X.ρ y.val) := by
  rw [map_mul]
  refine tensor_induction (U.space i) (X.ρ x.val)
    (fun u => h i _ x.property (Dual.ofLin G u)) (fun t =>
      TensorProduct.map (p (i+j)) LinearMap.id (t * X.ρ y.val) =
        TensorProduct.map (p i) LinearMap.id t *
        TensorProduct.map (p j) LinearMap.id (X.ρ y.val)) ?_ ?_
  · intro a b ha hb
    rw [add_mul,map_add,map_add,ha,hb,add_mul]
  intro a k
  refine tensor_induction (U.space j) (X.ρ y.val)
    (fun u => h j _ y.property (Dual.ofLin G u)) (fun t =>
      TensorProduct.map (p (i+j)) LinearMap.id ((a.val ⊗ₜ[K] k) * t) =
        TensorProduct.map (p i) LinearMap.id (a.val ⊗ₜ[K] k) *
        TensorProduct.map (p j) LinearMap.id t) ?_ ?_
  · intro b c hb hc
    rw [mul_add,map_add,map_add,hb,hc,mul_add]
  intro b l
  rw [Algebra.TensorProduct.tmul_mul_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,
    TensorProduct.map_tmul,Algebra.TensorProduct.tmul_mul_tmul,hm i j a b]
  rfl

end
end PhaseTwo.HeightGraded
