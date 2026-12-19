import CharTwo.FixedAlgebras

/-! # Equivariant morphisms, restrictions and invariant subalgebras -/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B C D R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
  [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : AffineGroup K D}

theorem Smooth.reduced_tensor [CharP K 2] [Algebra.FiniteType K A] (s : G.Smooth)
    (B : Type) [CommRing B] [Algebra K B] [IsReduced B] : IsReduced (B ⊗[K] A) := by
  let := s.tensor_reduced B
  let e := Algebra.TensorProduct.comm K B A
  exact ⟨fun x hx => e.injective ((hx.map e).eq_zero.trans (map_zero e).symm)⟩

theorem Hom.inFirst [CharP K 2] (f : G.Hom H) {g : G.Point R} (h : G.InFirst g) :
    H.InFirst (f.point g) := by
  intro a
  rw [Hom.point_eval, h, f.counit]

namespace AlgebraAction
variable {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {Z : H.AlgebraAction C}

def Equivariant (X : G.AlgebraAction B) (Y : G.AlgebraAction C) (f : B →ₐ[K] C) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (p : C →ₐ[K] R) (g : G.Point R),
    (Y.point p g).comp f = X.point (p.comp f) g

theorem equivariant_iff {f : B →ₐ[K] C} :
    X.Equivariant Y f ↔ ∀ b, Y.ρ (f b) =
      Algebra.TensorProduct.map f (AlgHom.id K A) (X.ρ b) := by
  constructor
  · intro h b
    rw [← Y.point_universal, ← AlgHom.comp_apply, h, point_def]
    generalize X.ρ b = t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add, hs, ht, map_add]
    | tmul x a =>
      rw [productMap_apply_tmul, Algebra.TensorProduct.map_tmul]
      change (f x ⊗ₜ[K] (1 : A)) * ((1 : C) ⊗ₜ[K] a) = f x ⊗ₜ[K] a
      rw [tmul_mul_tmul, mul_one, one_mul]
  · intro h R _ _ p g
    apply AlgHom.ext
    intro b
    rw [AlgHom.comp_apply, point_def, h, point_def]
    generalize X.ρ b = t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]
    | tmul x a => rw [Algebra.TensorProduct.map_tmul, productMap_apply_tmul, productMap_apply_tmul]; rfl

namespace Equivariant
variable {f : B →ₐ[K] C}

theorem on_rep (h : X.Equivariant Y f) (u : G.Dual) (b : B) :
    Y.rep.action u (f b) = f (X.rep.action u b) := by
  change Bar.FiniteGroup.slice u.lin (Y.ρ (f b)) = f (Bar.FiniteGroup.slice u.lin (X.ρ b))
  rw [(equivariant_iff.mp h) b]
  generalize X.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul c a =>
    rw [Algebra.TensorProduct.map_tmul, Bar.FiniteGroup.slice_simple,
      Bar.FiniteGroup.slice_simple, map_smul]
    rfl

theorem on_act (h : X.Equivariant Y f) (g : G.Point K) (b : B) :
    Y.act g (f b) = f (X.act g b) := by rw [act_apply, act_apply, h.on_rep]

theorem on_deriv (h : X.Equivariant Y f) (v : G.lie) (b : B) :
    Y.deriv v (f b) = f (X.deriv v b) := h.on_rep v.val b

theorem on_first (h : X.Equivariant Y f) {b : B} (hb : b ∈ X.firstInvariants) :
    f b ∈ Y.firstInvariants := by
  intro R _ _ p g hg
  exact (DFunLike.congr_fun (h p g) b).trans (hb R _ _ hg)

end Equivariant

variable (X)

/-- Descent to a surjective homomorphic image, with the coaction
constructed on generators. -/
def descend (f : B →ₐ[K] C) (hf : Function.Surjective f) (ρ : C →ₐ[K] C ⊗[K] A)
    (h : ∀ (R : Type) [CommRing R] [Algebra K R] (p : C →ₐ[K] R) (g : G.Point R),
      (actValue ρ p g).comp f = X.point (p.comp f) g) : G.AlgebraAction C where
  ρ := ρ
  one p := by
    apply AlgHom.ext
    intro c
    obtain ⟨b, rfl⟩ := hf c
    rw [← AlgHom.comp_apply, h, point_one]
    rfl
  mul p g k := by
    apply AlgHom.ext
    intro c
    obtain ⟨b, rfl⟩ := hf c
    rw [← AlgHom.comp_apply, h, ← AlgHom.comp_apply (actValue _ _ k), h, h, point_mul]

/-- Equivariance using a homomorphism of the acting groups. -/
def Over (X : G.AlgebraAction B) (Z : H.AlgebraAction C) (f : G.Hom H) (p : C →ₐ[K] B) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (q : B →ₐ[K] R) (g : G.Point R),
    (X.point q g).comp p = Z.point (q.comp p) (f.point g)

theorem Over.pull_first [CharP K 2] {X : G.AlgebraAction B} {f : G.Hom H} {p : C →ₐ[K] B}
    (h : X.Over Z f p) {c : C} (hc : c ∈ Z.firstInvariants) : p c ∈ X.firstInvariants := by
  intro R _ _ q g hg
  exact (DFunLike.congr_fun (h q g) c).trans (hc R _ _ (f.inFirst hg))

end AlgebraAction
end
end CharTwo.AffineGroup
