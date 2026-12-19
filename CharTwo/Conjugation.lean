import CharTwo.ReducedAction

/-! # Conjugation on the group and on the reduced scheme of involutions -/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] (G : AffineGroup K A)

def input (B : Type) [CommRing B] [Algebra K B] : G.Point (B ⊗[K] A) := ⟨includeRight⟩

def leftPoint (p : A →ₐ[K] B) : G.Point (B ⊗[K] A) := ⟨includeLeft.comp p⟩

def conjugationMap : A →ₐ[K] A ⊗[K] A :=
  ((G.input A)⁻¹ * G.leftPoint (AlgHom.id K A) * G.input A).eval

theorem conjugation_eval (p : A →ₐ[K] R) (g : G.Point R) :
    actValue G.conjugationMap p g = (g⁻¹ * ⟨p⟩ * g).eval := by
  let f := productMap p g.eval
  have e₁ : Point.extend f (G.leftPoint (AlgHom.id K A)) = (⟨p⟩ : G.Point R) :=
    Point.ext (AlgHom.ext (product_left _ _))
  have e₂ : Point.extend f (G.input A) = g :=
    Point.ext (AlgHom.ext (product_right _ _))
  change (Point.extend f ((G.input A)⁻¹ * G.leftPoint (AlgHom.id K A) * G.input A)).eval = _
  rw [map_mul, map_mul, map_inv, e₁, e₂]

def conjugation : G.AlgebraAction A where
  ρ := G.conjugationMap
  one p := by rw [conjugation_eval, inv_one, one_mul, mul_one]
  mul p g h := by
    rw [conjugation_eval, conjugation_eval, conjugation_eval]
    change ((g*h)⁻¹ * (⟨p⟩ : G.Point _) * (g*h)).eval =
      (h⁻¹ * (g⁻¹ * ⟨p⟩ * g) * h).eval
    simp only [mul_inv_rev, mul_assoc]

theorem conjugation_point (p : A →ₐ[K] R) (g : G.Point R) :
    G.conjugation.point p g = (g⁻¹ * ⟨p⟩ * g).eval := G.conjugation_eval p g

theorem conjugation_act (g : G.Point K) : G.conjugation.act g = (conjugate g).pull :=
  G.conjugation_point (AlgHom.id K A) (base A g)

theorem conjugation_stable :
    G.conjugation.Preserves (Inversion.equations G.σ) := by
  intro R _ _ _ p g h
  let x : G.Point R := ⟨p⟩
  have hx : x ^ 2 = 1 := (G.involution_ker x).mp
    (radical_le_ker _ p inferInstance h)
  have h' : (g⁻¹ * x * g) ^ 2 = 1 := by
    rw [sq] at hx ⊢
    simp only [mul_assoc, mul_inv_cancel_left, ← mul_assoc x x, hx, one_mul, inv_mul_cancel]
  rw [conjugation_point]
  exact Ideal.le_radical.trans ((G.involution_ker _).mpr h')

variable [CharP K 2] [Algebra.FiniteType K A] (s : G.Smooth)

def involutionAction : G.AlgebraAction G.Involutions :=
  G.conjugation.reducedAction _ s G.conjugation_stable

theorem involution_equivariant :
    G.conjugation.Equivariant (G.involutionAction s) (Inversion.restrict G.σ) :=
  G.conjugation.reduced_equivariant _ s G.conjugation_stable

theorem involution_point (p : G.Involutions →ₐ[K] R) (g : G.Point R) :
    ((G.involutionAction s).point p g).comp (Inversion.restrict G.σ) =
      (g⁻¹ * Point.extend p G.universalI * g).eval :=
  (G.involution_equivariant s p g).trans (G.conjugation_point _ _)

theorem involution_act (g : G.Point K) : (G.involutionAction s).act g = actI g := by
  apply AlgHom.ext
  intro a
  obtain ⟨a, rfl⟩ := Inversion.restrict_surjective G.σ a
  rw [AlgebraAction.Equivariant.on_act (G.involution_equivariant s), G.conjugation_act]
  rfl

theorem involution_invariants :
    (G.involutionAction s).firstInvariants = (G.involutionAction s).lieInvariants :=
  AlgebraAction.first_eq_lie _

namespace Hom
variable {G} [Algebra.FiniteType K B] {H : AffineGroup K B} (f : G.Hom H) (t : H.Smooth)

theorem involution_over :
    (G.involutionAction s).Over (H.involutionAction t) f f.pullI := by
  intro R _ _ p g
  apply AlgHom.ext
  intro b
  obtain ⟨a, rfl⟩ := Inversion.restrict_surjective H.σ b
  rw [AlgHom.comp_apply, pullI_restrict, ← AlgHom.comp_apply, G.involution_point,
    ← AlgHom.comp_apply ((H.involutionAction t).point _ _), H.involution_point,
    ← point_eval, map_mul, map_mul, map_inv]
  rfl

theorem pullI_invariant {a : H.Involutions} (h : a ∈ (H.involutionAction t).firstInvariants) :
    f.pullI a ∈ (G.involutionAction s).firstInvariants :=
  AlgebraAction.Over.pull_first (f.involution_over s t) h

end Hom
end
end CharTwo.AffineGroup
