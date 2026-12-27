import CharTwo.BarYonedaProduct
import CharTwo.BarRestriction

/-!
# Restriction of Yoneda extensions along a homomorphism

The middle modules are unchanged as additive groups. Their actions
are restricted along the algebra map. Endpoint identifications allow
the two trivial modules to keep their original names.
-/
namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    {ε : A →ₐ[K] K} {θ : B →ₐ[K] K} (F : A →ₐ[K] B) (hF : ∀ a, θ (F a) = ε a)

def restrictObj (X : Obj B) : Obj A where
  V := X.V
  act := Module.compHom X.V F.toRingHom

variable {X Y : Obj B} {X' Y' : Obj A}

abbrev Ident (X' : Obj A) (X : Obj B) := X'.V ≃ₗ[A] (restrictObj F X).V

def unitIdent : Ident F (unitObj ε) (unitObj θ) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    change ε a * val ε x = θ (F a) * val ε x
    rw [hF]

def restrictHom (f : Hom X Y) : Hom (restrictObj F X) (restrictObj F Y) where
  toFun x := f x
  map_add' x y := map_add f x y
  map_smul' a x := map_smul f (F a) (show X.V from x)

def Short.restrict (s : Short X Y) (r : Ident F X' X) (t : Ident F Y' Y) : Short X' Y' where
  M := restrictObj F s.M
  i := (restrictHom F s.i).comp r.toLinearMap
  p := t.symm.toLinearMap.comp (restrictHom F s.p)
  inj := fun _ _ h => r.injective (s.inj h)
  surj y := by
    obtain ⟨x,hx⟩ := s.surj (t y)
    exact ⟨x,(congrArg t.symm hx).trans (t.symm_apply_apply y)⟩
  exact := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr ((congrArg t.symm (s.zero (r x))).trans (map_zero _))
    · intro m hm
      have hx : s.p m = 0 := t.symm.injective ((LinearMap.mem_ker.mp hm).trans (map_zero _).symm)
      obtain ⟨x,hx⟩ := s.lift hx
      exact ⟨r.symm x,(congrArg s.i (r.apply_symm_apply x)).trans hx⟩

def Seq.restrict {X : Obj B} {X' : Obj A} {n : ℕ} (e : Seq X Y n)
    (r : Ident F X' X) (t : Ident F Y' Y) : Seq X' Y' n :=
  match e with
  | .one s => .one (s.restrict F r t)
  | .cons s e => .cons (s.restrict F r (LinearEquiv.refl A _))
      (restrict e (LinearEquiv.refl A _) t)

def toResolution (u : ToI θ X) : ToI ε (restrictObj F X) where
  toFun x := restrictI F hF (u x)
  map_add' x y := (congrArg (restrictI F hF) (map_add u x y)).trans (map_add _ _ _)
  map_smul' a x :=
    (congrArg (restrictI F hF) (map_smul u (F a) (show X.V from x))).trans (restrictI_act _ _ _ a)

variable [Module.Finite K A] [Module.Finite K B] {p n : ℕ} {u : ToI θ X} {v : ToI θ Y}

theorem Short.Rep.restrict {s : Short X Y} (h : s.Rep θ p u v)
    (r : Ident F X' X) (t : Ident F Y' Y) :
    (s.restrict F r t).Rep ε p ((toResolution F hF u).comp r.toLinearMap)
      ((toResolution F hF v).comp t.toLinearMap) := by
  obtain ⟨f,hf,hi,hp⟩ := h
  refine ⟨toResolution F hF f,fun m => restrictI_degree _ _ p (hf m),
    fun x => congrArg (restrictI F hF) (hi (r x)),?_⟩
  intro m
  change δ ε (restrictI F hF (f m)) =
    restrictI F hF (v (t (t.symm (s.p m))))
  exact (restrictI_differential F hF (f m)).symm.trans (congrArg (restrictI F hF)
    ((hp m).trans (congrArg v (t.apply_symm_apply (s.p m)).symm)))

theorem Seq.Rep.restrict {e : Seq X Y n} (h : e.Rep θ p u v)
    (r : Ident F X' X) (t : Ident F Y' Y) :
    (e.restrict F r t).Rep ε p ((toResolution F hF u).comp r.toLinearMap)
      ((toResolution F hF v).comp t.toLinearMap) := by
  induction h generalizing X' Y' with
  | one h => exact .one (h.restrict F hF r t)
  | cons h _ ih =>
    exact .cons (h.restrict F hF r (LinearEquiv.refl A _)) (ih (LinearEquiv.refl A _) t)

end
end CharTwo.Bar.Yoneda
