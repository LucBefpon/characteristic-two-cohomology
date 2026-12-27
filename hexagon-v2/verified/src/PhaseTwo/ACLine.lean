import PhaseTwo.ACExtreme

/-! # Coefficients of a translated section on a root line -/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


omit [CharP K 2] [Algebra.FiniteType K A]

variable {μ : F.P} {f : A} (p : F.Parameter a)

def linePoly (p : F.Parameter a) (f : A) (g : G.Point K) : K[X] :=
  p.path.eval (G.regularR g f)

def lineCoeff (p : F.Parameter a) (n : ℕ) (f : A) : A :=
  G.rightRegular.rep.coeff ((lcoeff K n).comp p.path.eval.toLinearMap) f

theorem linePoly_eval (f : A) (g : G.Point K) (x : K) :
    (linePoly p f g).eval x = (p.u x * g).eval f := by
  rw [linePoly,← Point.specializeAt_eval,p.path_at,← G.regular_apply,G.regular_right]
  rfl

theorem lineCoeff_eval (n : ℕ) (f : A) (g : G.Point K) :
    g.eval (lineCoeff p n f) = (linePoly p f g).coeff n := by
  change (G.pointDual g).lin (G.rightRegular.rep.coeff _ f) = _
  rw [Representation.coeff_eval,point_action]
  rfl

theorem linePoly_zero (f : A) (g : G.Point K) :
    (linePoly p f g).coeff 0 = g.eval f := by
  rw [coeff_zero_eq_eval_zero,linePoly_eval,p.zero,one_mul]

theorem SectionWeight.line (h : SectionWeight d lam μ f) (sep : G.separating) (n : ℕ) :
    SectionWeight d lam (μ+n • a) (lineCoeff p n f) := by
  obtain ⟨he,hl⟩ := (induced_iff sep).mp h.section_mem
  constructor
  · apply (induced_iff sep).mpr
    constructor
    · intro t
      apply sep
      intro g
      have hp : linePoly p f (g * F.T.τ t) =
          C (character (-lam) t : K) * linePoly p f g := by
        apply Polynomial.funext
        intro x
        rw [eval_mul,eval_C,linePoly_eval,linePoly_eval,← mul_assoc,← G.regular_apply,
          ← G.regular_right,he t,map_smul,Pi.smul_apply,smul_eq_mul]
        rfl
      rw [← G.regular_apply,regular_right,regular_apply,map_smul,smul_eq_mul,
        lineCoeff_eval,hp,coeff_C_mul,lineCoeff_eval]
    · intro u hu
      apply sep
      intro g
      have hp : linePoly p f (g*u) = linePoly p f g := by
        apply Polynomial.funext
        intro x
        rw [linePoly_eval,linePoly_eval,← mul_assoc,← G.regular_apply,← G.regular_right,hl u hu]
        rfl
      rw [← G.regular_apply,regular_right,regular_apply,lineCoeff_eval,hp,lineCoeff_eval]
  rintro _ ⟨t,rfl⟩
  have hw := (d.weights.mem_eig _).mp h.eig _ ⟨t,rfl⟩
  change G.regularL (F.T.τ t) f = F.T.χ μ _ • f at hw
  rw [F.T.χ_apply] at hw
  apply sep
  intro g
  have hp : linePoly p f ((F.T.τ t)⁻¹*g) =
      C (character μ t : K) * (linePoly p f g).comp (C (character a t : K) * X) := by
    apply Polynomial.funext
    intro x
    have hu : p.u x * ((F.T.τ t)⁻¹*g) =
        (F.T.τ t)⁻¹ * (p.u ((character a t : K) * x) * g) := by
      rw [← p.scales,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul]
    rw [linePoly_eval,hu,← G.regular_apply,← G.regular_left,hw,map_smul,Pi.smul_apply,
      smul_eq_mul,eval_mul,eval_C,eval_comp,eval_mul,eval_X,eval_C,linePoly_eval]
    rfl
  change g.eval _ = g.eval (F.T.χ (μ+n • a) (F.T.τ t) • _)
  rw [F.T.χ_apply,← G.regular_apply,regular_left,regular_apply,map_smul,smul_eq_mul,
    lineCoeff_eval,hp,coeff_C_mul,comp_C_mul_X_coeff,lineCoeff_eval,character_add,
    character_nsmul,Units.val_mul,Units.val_pow_eq_pow_val]
  ring

end
end CharTwo.PhaseTwo.AC
