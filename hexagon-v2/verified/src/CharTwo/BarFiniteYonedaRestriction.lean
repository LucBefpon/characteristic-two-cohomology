import CharTwo.BarFiniteYonedaGrading

/-!
# Restriction preserves finite extensions and their diagrams

No flatness or injectivity of the algebra morphism is needed. The
finite-dimensionality argument uses only equality of the two underlying
field actions on each restricted module. Each generating comparison
restricts to a comparison with the corresponding endpoint maps.
-/

namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    {ε : A →ₐ[K] K} {θ : B →ₐ[K] K} (F : A →ₐ[K] B) (hF : ∀ a, θ (F a) = ε a)
    {X Y U V : Obj B} {X' Y' U' V' : Obj A} {p q n : ℕ}

theorem Obj.Finite.restrict [Module.Finite K B] (h : X.Finite) : (restrictObj F X).Finite := by
  let _ : Module K X.V := Module.compHom X.V (algebraMap K B)
  let _ : IsScalarTower K B X.V := IsScalarTower.of_compHom K B X.V
  let _ : Module.Finite K X.V := Module.Finite.trans B X.V
  let _ : Module A X.V := Module.compHom X.V F.toRingHom
  let _ : IsScalarTower K A X.V :=
    IsScalarTower.of_algebraMap_smul fun c x => by
      change F (algebraMap K A c) • (show X.V from x) = (algebraMap K B c) • (show X.V from x)
      rw [F.commutes]
  exact Module.Finite.of_restrictScalars_finite K A X.V

theorem Seq.FiniteTerms.restrict [Module.Finite K B] {e : Seq X Y n} (h : e.FiniteTerms)
    (r : Ident F X' X) (t : Ident F Y' Y) : (e.restrict F r t).FiniteTerms := by
  induction e generalizing X' Y' with
  | one s => exact Obj.Finite.restrict F (X := s.M) h
  | cons s d ih => exact ⟨Obj.Finite.restrict F (X := s.M) h.1,ih h.2 (LinearEquiv.refl A _) t⟩

theorem Extension.FiniteTerms.restrict [Module.Finite K B] {x : Extension θ n}
    (h : x.FiniteTerms) : (x.restrict F hF).FiniteTerms := by
  cases x with
  | zero => exact True.intro
  | positive e =>
    exact Seq.FiniteTerms.restrict F (e := e) h (unitIdent F hF) (unitIdent F hF)

def restrictEndpoint (r : Ident F X' X) (t : Ident F Y' Y) (a : Hom X Y) : Hom X' Y' :=
  t.symm.toLinearMap.comp ((restrictHom F a).comp r.toLinearMap)

theorem restrictEndpoint_id (r : Ident F X' X) :
    restrictEndpoint F r r LinearMap.id = LinearMap.id :=
  LinearMap.ext fun x => r.symm_apply_apply x

theorem Short.Maps.restrict {e : Short X Y} {d : Short U V} {a : Hom X U} {b : Hom Y V}
    (h : e.Maps d a b) (r : Ident F X' X) (t : Ident F Y' Y)
    (r' : Ident F U' U) (t' : Ident F V' V) :
    (e.restrict F r t).Maps (d.restrict F r' t') (restrictEndpoint F r r' a)
      (restrictEndpoint F t t' b) := by
  obtain ⟨f,hi,hp⟩ := h
  refine ⟨restrictHom F f,?_,?_⟩
  · intro x
    exact (hi (r x)).trans (congrArg d.i (r'.apply_symm_apply (a (r x))).symm)
  · intro m
    exact congrArg t'.symm ((hp m).trans (congrArg b (t.apply_symm_apply (e.p m)).symm))

theorem Seq.Maps.restrict {e : Seq X Y n} {d : Seq U V n} {a : Hom X U} {b : Hom Y V}
    (h : e.Maps d a b) (r : Ident F X' X) (t : Ident F Y' Y)
    (r' : Ident F U' U) (t' : Ident F V' V) :
    (e.restrict F r t).Maps (d.restrict F r' t') (restrictEndpoint F r r' a)
      (restrictEndpoint F t t' b) := by
  induction h generalizing X' Y' U' V' with
  | one h => exact .one (h.restrict F r t r' t')
  | cons h _ ih =>
    exact .cons (h.restrict F r (LinearEquiv.refl A _) r' (LinearEquiv.refl A _))
      (ih (LinearEquiv.refl A _) t (LinearEquiv.refl A _) t')

theorem Extension.Diagram.restrict {x y : Extension θ n} (h : x.Diagram y) :
    (x.restrict F hF).Diagram (y.restrict F hF) := by
  cases x <;> cases y
  · exact congrArg (restrictEndpoint F (unitIdent F hF) (unitIdent F hF)) h
  · have k := Seq.Maps.restrict F h (unitIdent F hF) (unitIdent F hF)
      (unitIdent F hF) (unitIdent F hF)
    rwa [restrictEndpoint_id] at k

end
end CharTwo.Bar.Yoneda
