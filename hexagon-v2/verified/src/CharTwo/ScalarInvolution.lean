import CharTwo.ScalarAction
import CharTwo.ScalarQuotient
import CharTwo.TateInvariant

/-!
# Involution evaluation under scalar extension

The equalizer equations of inversion are linear in the coordinate
function. Their ideal extends exactly. The reduced schemes therefore
agree under the geometric reducedness hypothesis. On every test algebra
the descent of the universal point commutes with conjugation.
-/
namespace CharTwo.AffineGroup
open Symbol Frontier.Tate
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L]

private theorem equations_map {B : Type} [CommRing B] [Algebra L B]
    {i : A →+* B} (h : Scalar.Extends K L i) (s : A →ₐ[K] A) (t : B →ₐ[L] B)
    (hc : ∀ a, i (s a) = t (i a)) :
    (Inversion.equations s).map i = Inversion.equations t := by
  let u : A →ₗ[K] A := LinearMap.id - s.toLinearMap
  let v : B →ₗ[L] B := LinearMap.id - t.toLinearMap
  have he (a : A) : i (u a) = v (i a) := by
    change i (a - s a) = i a - t (i a)
    rw [map_sub,hc]
  have hr : Set.range u = Set.range (fun a => a - s a) :=
    congrArg Set.range (funext fun _ => rfl)
  have ht : Set.range v = Set.range (fun b => b - t b) :=
    congrArg Set.range (funext fun _ => rfl)
  simpa only [Inversion.equations,hr,ht] using h.values u v he

theorem extendField_equations : (Inversion.equations G.σ).map (Scalar.incl K L A) =
    Inversion.equations (G.extendField L).σ :=
  equations_map L (Scalar.Extends.original K L A) G.σ (G.extendField L).σ (G.extendField_inv L)

def scalarI : G.Involutions →+* (G.extendField L).Involutions :=
  Scalar.reduction (Scalar.incl K L A) (G.extendField_equations L)

theorem scalarI_restrict (a : A) :
    G.scalarI L (Inversion.restrict G.σ a) =
      Inversion.restrict (G.extendField L).σ (Scalar.incl K L A a) := rfl

theorem scalarI_extends [IsReduced (L ⊗[K] G.Involutions)] :
    Scalar.Extends K L (G.scalarI L) :=
  (Scalar.Extends.original K L A).reduction (G.extendField_equations L)

def extendI [IsReduced (L ⊗[K] G.Involutions)] :
    L ⊗[K] G.Involutions ≃ₐ[L] (G.extendField L).Involutions := (G.scalarI_extends L).equiv

theorem extendI_one [IsReduced (L ⊗[K] G.Involutions)] (x : G.Involutions) :
    G.extendI L ((1 : L) ⊗ₜ[K] x) = G.scalarI L x := (G.scalarI_extends L).equiv_one x

variable [CharP K 2] [CharP L 2]

theorem scalarI_eval (x : G.T) :
    G.scalarI L (G.evalT x) = (G.extendField L).evalT (G.scalarT L x) := by
  obtain ⟨a,rfl⟩ := cls_surjective _ x
  rfl

theorem extendT_eval {R : Type} [CommRing R] [Algebra L R]
    (p : (G.extendField L).Involutions →ₐ[L] R) (c : L) (x : G.T) :
    p ((G.extendField L).evalT (G.extendT L (c ⊗ₜ[K] x))) =
      algebraMap L R c * p (G.scalarI L (G.evalT x)) := by
  rw [extendT,(G.scalarT_extends L).equiv_tmul,G.scalarI_eval,map_smul,map_smul,Algebra.smul_def]

variable [Algebra.FiniteType K A] (s : G.Smooth) [IsReduced (L ⊗[K] G.Involutions)]

theorem scalarI_point (R : Type) [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (p : (G.extendField L).Involutions →ₐ[L] R) (g : (G.extendField L).Point R) :
    (G.scalarI_extends L).point (((G.extendField L).involutionAction (s.extendField L)).point p g) =
      (G.involutionAction s).point ((G.scalarI_extends L).point p) (G.restrictPoint L R g) := by
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective _ x
  rw [Scalar.Extends.point_apply,G.scalarI_restrict,← AlgHom.comp_apply,involution_point,
    ← AlgHom.comp_apply ((G.involutionAction s).point _ _),involution_point]
  change (G.restrictPoint L R (g⁻¹ * Point.extend p (G.extendField L).universalI * g)).eval a = _
  rw [map_mul,map_mul,map_inv]
  rfl

theorem scalarI_first {x : G.Involutions} (hx : x ∈ (G.involutionAction s).firstInvariants) :
    G.scalarI L x ∈ ((G.extendField L).involutionAction (s.extendField L)).firstInvariants :=
  scalar_first (G.scalarI_extends L) _ _ (G.scalarI_point L s) hx

theorem evalT_surjective_descend (s : G.Smooth) (L : Type) [Field L] [Algebra K L] [CharP L 2]
    [IsReduced (L ⊗[K] G.Involutions)]
    (h : Function.Surjective ((G.extendField L).evalTFirst (s.extendField L))) :
    Function.Surjective (G.evalTFirst s) :=
  scalar_surjective (G.scalarI_extends L) _ _ (G.scalarT_extends L)
    (G.evalTFirst s) ((G.extendField L).evalTFirst (s.extendField L))
    (fun a => (G.scalarI_eval L a).symm) (fun _ => G.scalarI_first L s) h

end
end CharTwo.AffineGroup
