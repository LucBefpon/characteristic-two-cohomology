import PhaseTwo.LineFieldMap
import PhaseTwo.UpperFieldRecognition

/-! # Reflection of partner existence and of line fields along Levi inclusions -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {H : AffineGroup K B} (f : H.Hom G) (v : Null H)

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem closed_group (h : f.ClosedImmersion) : Function.Surjective f.pullI := by
  intro b
  obtain ⟨c,rfl⟩ := Inversion.restrict_surjective H.σ b
  obtain ⟨a,rfl⟩ := h c
  exact ⟨Inversion.restrict G.σ a,rfl⟩

theorem closed_cone (h : f.ClosedImmersion) : Function.Surjective f.pullN := by
  choose u hu using (fun i => h (H.coordLift i))
  let e : H.Q →ₐ[K] G.Q := MvPolynomial.aeval (fun i => G.linearJet (u i))
  have he : f.pullQ.comp e = AlgHom.id K H.Q := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.id_apply]
    unfold e
    rw [MvPolynomial.aeval_X,f.pullQ_linearJet,hu,H.linearJet_coordLift]
  intro b
  obtain ⟨c,rfl⟩ := H.polyD.restrict_surjective b
  refine ⟨G.polyD.restrict (e c),?_⟩
  rw [f.pullN_restrict,← AlgHom.comp_apply f.pullQ e,he,AlgHom.id_apply]

variable (redG : G.Reductive) (redH : H.Reductive)
    (hf : CharTwo.AstraSprint.Levi.IsLevi (f.scalarExtension (AlgebraicClosure K)))

include hf in
theorem levi_field :
    field redG (push f v) = field redH v :=
  field_push_eq v (matches_levi redG redH f hf) (closed_group f (UpperField.closed_descent hf.1))

include hf in
theorem levi_iff :
    (∃! φ, Canonical redG (push f v) φ) ↔ ∃! φ, Canonical redH v φ := by
  rw [← trivial_iff,← trivial_iff,levi_field f v redG redH hf]

variable {R : Type} [CommRing R] [Algebra K R] [IsReduced R]

include hf in
theorem levi_forward (x : H.Cone →ₐ[K] R) :
    (∃! y, Paired redG (x.comp f.pullN) y) ↔ ∃! y, Paired redH x y := by
  rw [group_exists,group_exists]
  have h := matches_levi redG redH f hf
  simp only [AlgHom.comp_apply,h.forward_natural]
  refine ⟨?_,fun h _ => h _⟩
  intro h b
  obtain ⟨a,rfl⟩ := closed_group f (UpperField.closed_descent hf.1) b
  exact h a

include hf in
theorem levi_backward (y : H.Involutions →ₐ[K] R) :
    (∃! x, Paired redG x (y.comp f.pullI)) ↔ ∃! x, Paired redH x y := by
  rw [cone_exists,cone_exists]
  have h := matches_levi redG redH f hf
  simp only [AlgHom.comp_apply,h.backward_natural]
  refine ⟨?_,fun h _ => h _⟩
  intro h b
  obtain ⟨a,rfl⟩ := closed_cone f (UpperField.closed_descent hf.1) b
  exact h a

end
end PhaseTwo.LineField
