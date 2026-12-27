import PhaseTwo.DLineCoefficient

/-! # The integrated line as an embedded additive subgroup -/

namespace PhaseTwo.DLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint Polynomial
open CharTwo.AstraSprint.Lines CharTwo.Extension.Splitting CharTwo.Extension.Integration
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

variable (red : G.Reductive) (x : Null G)

def curve : (additiveLine K).Hom G := (Rep.canonical_integrates red x).choose

theorem velocity : (curve red x).tangent (lineArc K).tangent = x.val :=
  (Rep.canonical_integrates red x).choose_spec.1

theorem at_scalar (t : K) : (curve red x).point (linePoint K t) = line red x t :=
  (Rep.canonical_integrates red x).choose_spec.2 t

theorem unique_curve {φ : (additiveLine K).Hom G}
    (h : ∀ t : K, φ.point (linePoint K t) = (expPoint red (scale x t)).val) :
    φ = curve red x := by
  apply Hom.ext
  apply AlgHom.ext
  intro a
  apply additiveLine_separating K
  intro p
  have eq : φ.point p = (curve red x).point p := by
    rw [← linePoint_eval p,at_scalar]
    exact h _
  rw [← Hom.point_eval,← Hom.point_eval,eq]

theorem conjugate_dilation (c : Kˣ) :
    ∃ g : G.Point K, ∀ t : K, (conjugate g).point (line red x t) =
      line red x ((c : K) * t) := by
  obtain ⟨g,hg⟩ := Rep.scalable red x.property c
  refine ⟨g⁻¹,fun t => ?_⟩
  rw [conjugate_at,inv_inv,← line_translate]
  have he : scale (tr x g) t = scale x ((c : K) * t) := by
    apply Subtype.ext
    change t • localAd g x.val = _
    rw [hg,smul_smul,mul_comm]
    rfl
  rw [line,he]
  rfl

theorem dilations (a : A) (c : Kˣ) :
    aeval (C (c : K) * X) ((curve red x).pull a) ∈ (curve red x).pull.range := by
  obtain ⟨g,hg⟩ := conjugate_dilation red x c
  refine ⟨(conjugate g).pull a,?_⟩
  apply Polynomial.funext
  intro t
  have he : (aeval t).comp (aeval (C (c : K) * X)) = aeval ((c : K) * t) := by
    rw [← aeval_algHom,coe_aeval_eq_eval,eval_mul,eval_C,eval_X]
  change (linePoint K t).eval ((curve red x).pull ((conjugate g).pull a)) =
    ((aeval t).comp (aeval (C (c : K) * X))) ((curve red x).pull a)
  rw [he]
  change _ = (linePoint K ((c : K) * t)).eval ((curve red x).pull a)
  rw [← Hom.point_eval,← Hom.point_eval,← Hom.point_eval,at_scalar,at_scalar,hg]

theorem closed (hx : x.val ≠ 0) : (curve red x).ClosedImmersion := by
  obtain ⟨a,ha⟩ : ∃ a, x.val.val.lin a ≠ 0 := by
    by_contra! h
    exact hx (Subtype.ext (Dual.ext h))
  refine surjective_of_dilations (curve red x).pull a ?_ (dilations red x a)
  have he := congrArg (fun v : G.lie => v.val.lin a) (velocity red x)
  change ((curve red x).tangent (lineArc K).tangent).val.lin a = _ at he
  rw [Hom.tangent_apply,lineArc_unit] at he
  exact he ▸ ha

end
end PhaseTwo.DLine
