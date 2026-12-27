import CharTwo.VertexCartanCell
import CharTwo.LocalCoroot
import CharTwo.FixedAlgebras

/-!
# Infinitesimal right translations on regular functions

Infinitesimal operators are taken in the actual right regular
representation. This identifies their evaluations on a root line,
their conjugation law, and the transformation of weights.
-/

noncomputable section
namespace CharTwo.AffineGroup.Cartier

open CharTwo.Lattice Symbol
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {v w : G.lie} {a b : F.P} {x : A}

/-- Right translation by an infinitesimal generator. -/
def field (G : AffineGroup K A) : G.lie →ₗ[K] Module.End K A :=
  G.rightRegular.rep.action.toLinearMap.comp G.lie.subtype

theorem field_product (v : G.lie) (x y : A) :
    field G v (x*y) = x*field G v y + y*field G v x := G.rightRegular.lie_product v x y

theorem point_action (g : G.Point K) (x : A) :
    G.rightRegular.rep.action (G.pointDual g) x = G.regularR g x := by
  change G.rightRegular.rep.onPoints g x = _
  rw [G.rightRegular_points]

theorem conjugate (g : G.Point K) (v : G.lie) (x : A) :
    G.regularR g (field G v x) = field G (localAd g v) (G.regularR g x) := by
  change G.regularR g _ = G.rightRegular.rep.action (localAd g v).val _
  rw [localAd_dual,map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,
    point_action,point_action,show G.regularR g⁻¹ (G.regularR g x) = x from by
      rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]]
  rfl

theorem bracket [CharP K 2] [Algebra.FiniteType K A] (v w : G.lie) (x : A) :
    field G (G.model.ad v w) x = field G v (field G w x) + field G w (field G v x) := by
  change G.rightRegular.rep.action (G.model.ad v w).val _ = _
  rw [G.model_ad,map_add,map_mul,map_mul]
  rfl

def Eigen (F : G.Flag) (a : F.P) (x : A) : Prop :=
  ∀ t, G.regularR (F.T.τ t) x = (character a t : K) • x

def Lower (F : G.Flag) (x : A) : Prop := ∀ u ∈ F.Uminus, G.regularR u x = x

theorem Eigen.field_shift (hx : Eigen F a x) (hv : F.T.Weight b v) :
    Eigen F (a+b) (field G v x) := by
  intro t
  rw [conjugate,hv,hx,map_smul,map_smul,LinearMap.smul_apply,smul_smul,
    character_add,Units.val_mul]

theorem Eigen.left (hx : Eigen F a x) (g : G.Point K) : Eigen F a (G.regularL g x) := by
  intro t
  rw [← G.commutesLR g (F.T.τ t),hx,map_smul]

theorem Lower.left (hx : Lower F x) (g : G.Point K) : Lower F (G.regularL g x) := by
  intro u hu
  rw [← G.commutesLR g u,hx u hu]

variable (sep : G.separating)
include sep

theorem coefficient (g : G.Point K) (x : A) :
    G.rightRegular.rep.coeff g.eval.toLinearMap x = G.regularL g⁻¹ x := by
  apply sep
  intro t
  change (G.pointDual t).lin _ = G.regular _ t
  rw [Representation.coeff_eval,point_action,AlgHom.toLinearMap_apply,
    ← G.regular_apply,regular_right,regular_left,inv_inv]

theorem value (g : G.Point K) (v : G.lie) (x : A) :
    G.regular (field G v x) g = v.val.lin (G.regularL g⁻¹ x) := by
  rw [← coefficient sep,Representation.coeff_eval]
  rfl

theorem commute (g : G.Point K) (v : G.lie) (x : A) :
    field G v (G.regularL g x) = G.regularL g (field G v x) := by
  apply sep
  intro t
  rw [← G.regular_apply,← G.regular_apply,G.regular_left,value sep,value sep,
    mul_inv_rev,inv_inv,← mul_apply_eq_comp,← map_mul]

theorem Eigen.tangent (hx : Eigen F a x) (hv : v ∈ subgroupLie F.T.τ.range) :
    field G v x = F.T.dChar a v • x := by
  apply sep
  intro g
  rw [← G.regular_apply,value sep,map_smul,smul_eq_mul,mul_comm,← G.regular_apply]
  change v.val.lin _ = G.regular x g * v.val.lin (F.T.charLift a)
  rw [← smul_eq_mul,← map_smul]
  apply F.T.tangent_restrict hv
  intro t
  rw [map_smul,F.T.charLift_eval,← G.regular_apply,G.regular_left,inv_inv,
    ← G.regular_right,hx,map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

variable [Infinite K]

theorem induced_iff : x ∈ d.inducedSpace a ↔ Eigen F (-a) x ∧ Lower F x := by
  rw [d.mem_inducedSpace]
  constructor
  · intro hx
    constructor
    · intro t
      apply sep
      intro g
      have he := hx.2.2 g _ ⟨t⁻¹,rfl⟩
      change G.regular x _ = F.T.χ a (F.T.τ t⁻¹) * G.regular x g at he
      rw [F.T.χ_apply,map_inv,inv_inv,character_inv] at he
      rw [← G.regular_apply,regular_right,he,character_neg,map_smul,smul_eq_mul]
      rfl
    intro u hu
    apply sep
    intro g
    rw [← G.regular_apply,regular_right]
    simpa only [inv_inv,G.regular_apply] using hx.2.1 g _ (unipotents_inv hu)
  rintro ⟨he,hl⟩
  refine ⟨⟨x,rfl⟩,fun g u hu => ?_,?_⟩
  · rw [← regular_right,hl _ (unipotents_inv hu)]
  rintro g _ ⟨t,rfl⟩
  change G.regular x _ = F.T.χ a (F.T.τ t) * G.regular x g
  rw [F.T.χ_apply,← regular_right,← map_inv,he,character_neg,character_inv,
    inv_inv,map_smul,Pi.smul_apply,smul_eq_mul]

variable [CharP K 2]

theorem parameter_value (p : F.Parameter a) (g : G.Point K) (x : A) :
    G.regular (field G p.vector x) g = (p.path.eval (G.regularL g⁻¹ x)).coeff 1 := by
  rw [value sep,p.vector_apply]

theorem kills_parameter (p : F.Parameter a) (hx : ∀ t, G.regularR (p.u t) x = x) :
    field G p.vector x = 0 := by
  apply sep
  intro g
  have he : p.path.eval (G.regularL g⁻¹ x) = Polynomial.C (g.eval x) := by
    apply Polynomial.funext
    intro t
    rw [← Point.specializeAt_eval,p.path_at,← G.regular_apply,G.regular_left,inv_inv,
      ← G.regular_right,hx,Polynomial.eval_C]
    rfl
  rw [← G.regular_apply,parameter_value sep,he,Polynomial.coeff_C,map_zero]
  simp

theorem Lower.kills (hx : Lower F x) (p : d.Root a) : field G p.minus.vector x = 0 :=
  kills_parameter sep _ fun t => hx _ (p.negative t)

omit [Infinite K] in
theorem smooth_square [Algebra.FiniteType K A] (s : G.Smooth)
    (h : ∀ v : G.lie, field G v x = 0) : x ∈ squares K A := by
  have hh : x ∈ G.rightRegular.firstInvariants := (G.rightRegular.first_deriv _).mpr h
  have he := (G.rightRegular.fixed_coeffs s _).mp hh (1 : G.Point K).eval.toLinearMap
  rwa [coefficient sep,inv_one,map_one,one_apply_eq_self] at he

end CharTwo.AffineGroup.Cartier
