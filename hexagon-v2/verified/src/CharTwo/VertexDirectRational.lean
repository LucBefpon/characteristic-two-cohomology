import CharTwo.VertexDirectDual
import CharTwo.SymbolCanonicalScheme

/-!
# Rationality of the inverse limit description of the canonical shift

The contragredient action on compatible Ext functionals is the point
action of a rational representation. Transport the given coaction along
the linear comparison, so no extra density hypothesis is needed.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
open AffineGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {n : ℕ} {p : ℤ} {h : Graded U X}

theorem transport (Y : G.Representation (Omega U n p))
    (hY : ∀ g x, Representation.onPoints Y g x = h.omegaAction n p g x) :
    ∃ V : G.Representation (LimitDual U n p),
      (∀ g x, Representation.onPoints V g x = limitAction h n p g x) ∧
      Y.Intertwines V (dualEquiv U n p).toLinearMap ∧
      V.Intertwines Y (dualEquiv U n p).symm.toLinearMap := by
  let e := dualEquiv U n p
  obtain ⟨V,hV⟩ := Representation.induce Y e.symm.toLinearMap e.symm.injective
    (fun _ _ => e.symm.surjective _)
  have he : Y.Intertwines V e.toLinearMap := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro u x
    apply e.symm.injective
    have hv := (Bar.FiniteGroup.intertwines_all _ _ _).mp hV u (e x)
    change Y.action u (e.symm (e x)) = e.symm (V.action u (e x)) at hv
    change e.symm (V.action u (e x)) = e.symm (e (Y.action u x))
    rw [←hv,e.symm_apply_apply,e.symm_apply_apply]
  refine ⟨V,fun g x => ?_,he,hV⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  have h₁ : Representation.onPoints V g (e y) = e (Representation.onPoints Y g y) :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mp he (G.pointDual g) y
  rw [h₁,hY]
  exact dualEquiv_action h g y

def RationalShift (h : Graded U X) (n : ℕ) (p : ℤ) : Prop :=
  ∃ (w : LimitDual U n p) (V : G.Representation (LimitDual U n p)),
    (∀ g x, Representation.onPoints V g x = limitAction h n p g x) ∧
    V.coact w = w ⊗ₜ[K] (1 : A) ∧
    (∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
      V.onTest S g (1 ⊗ₜ[K] w) = 1 ⊗ₜ[K] w) ∧
    ∀ i : ℤ, Module.Finite K (LimitDual U n (i+p)) ∧
      ∃ (f : U.space i ≃ₗ[K] LimitDual U n (i+p))
        (Z : G.Representation (LimitDual U n (i+p))),
        (∀ a, f a = limitMul a w) ∧
        (∀ g x, Representation.onPoints Z g x = limitAction h n (i+p) g x) ∧
        Representation.TestMap Z X.rep ((U.space i).subtype.comp f.symm.toLinearMap)

theorem rational_shift (hs : h.RationalShift n p) : RationalShift h n p := by
  obtain ⟨w,hw,Y,hY,hc,_,hy⟩ := hs
  obtain ⟨V,hV,he,_⟩ := transport Y hY
  let z := dualEquiv U n p w
  have hz : V.coact z = z ⊗ₜ[K] (1 : A) := by
    change V.coact ((dualEquiv U n p).toLinearMap w) = _
    rw [he,hc,TensorProduct.map_tmul]
    rfl
  refine ⟨z,V,hV,hz,?_,fun i => ?_⟩
  · intro S _ _ g
    rw [Representation.onTest_tmul,hz,Representation.specialize_tmul,one_smul,
      show g.eval.toLinearMap 1 = 1 from map_one g.eval]
  obtain ⟨hf,W,hW,he'⟩ := hy i
  obtain ⟨Z,hZ,_,hd⟩ := transport W hW
  let e := dualEquiv U n (i+p)
  let u := (U.space i).subtype.comp (hw.equiv i).symm.toLinearMap
  refine ⟨Module.Finite.equiv e,(hw.equiv i).trans e,Z,fun a => dualEquiv_mul a w,hZ,?_⟩
  have hu : W.Intertwines X.rep u := (Representation.intertwines_test _ _ _).mpr he'
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro v x
  exact ((Bar.FiniteGroup.intertwines_all _ _ _).mp hu v (e.symm x)).trans
    (congrArg u ((Bar.FiniteGroup.intertwines_all _ _ _).mp hd v x))

end
end CharTwo.Canonical.Direct
