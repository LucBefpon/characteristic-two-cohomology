import CharTwo.BarAlternateRestrictionSquare

/-!
# Functoriality with arbitrary comparison maps

Changing the acting algebra twice agrees with changing it along the
composite. Compatibility holds for composition of homogeneous lifts
and for the ordinary cocycle classes of all resolutions.
-/

namespace CharTwo.Bar.Alternate.Restriction
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  {ε : A →ₐ[K] K} {θ : B →ₐ[K] K} (F : A →ₐ[K] B)
  (R : Model θ) (S : Model ε)

variable {C : Type} [Ring C] [Algebra K C] {η : C →ₐ[K] K}
  (P : B →ₐ[K] C) (T : Model η)
  (hF : ∀ a, θ (F a) = ε a) (hP : ∀ b, η (P b) = θ b)

theorem comp_aug (a : A) (hF : ∀ a, θ (F a) = ε a) (hP : ∀ b, η (P b) = θ b) :
    η (P.comp F a) = ε a := (hP _).trans (hF _)

def Comparison.comp (u : Comparison F R S) (v : Comparison P T R) :
    Comparison (P.comp F) T S where
  map := u.map.comp v.map
  linear a x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.comp_apply,v.linear _ _,u.linear _ _]
  chain x := (u.chain _).trans (congrArg u.map (v.chain x))
  degree n x hx := u.degree n _ (v.degree n x hx)
  start c := (congrArg u.map (v.start c)).trans (u.start c)

theorem Comparison.onCycle_comp (u : Comparison F R S) (v : Comparison P T R) {q : ℕ}
    (z : T.Z q) :
    (Comparison.comp F R S P T u v).onCycle (fun a => comp_aug F P a hF hP) z =
      u.onCycle hF (v.onCycle hP z) := rfl

variable [CharP K 2] [Module.Finite K A] [Module.Finite K B] [Module.Finite K C]

theorem transport_comp (x : T.Ext) :
    transport F R S hF (transport P T R hP x) =
      transport (P.comp F) T S (fun a => comp_aug F P a hF hP) x := by
  obtain ⟨y,rfl⟩ := (bar T).surjective x
  rw [transport_bar,transport_bar,transport_bar]
  exact congrArg (bar S)
    (DFunLike.congr_fun (Bar.map_comp (augmentationMap F hF) (augmentationMap P hP)).symm y)

def onHom (q : ℕ) : R.Cohomology q →ₗ[K] S.Cohomology q :=
  (S.cohomologyEquiv q).toLinearMap.comp
    (((transport F R S hF).toLinearMap.comp (R.fromHom q)).codRestrict _ fun x =>
      transport_degree F R S hF (R.fromHom_mem x))

theorem fromHom_onHom {q : ℕ} (x : R.Cohomology q) :
    S.fromHom q (onHom F R S hF q x) = transport F R S hF (R.fromHom q x) :=
  S.fromHom_apply _

theorem onHom_class (u : Comparison F R S) {q : ℕ} (z : R.Z q) :
    onHom F R S hF q (R.classOf q z) = S.classOf q (u.onCycle hF z) :=
  S.fromHom_injective q ((fromHom_onHom F R S hF _).trans (natural F R S hF u z))

theorem onHom_product {p q : ℕ} (x : R.Cohomology p) (y : R.Cohomology q) :
    onHom F R S hF _ (R.product x y) = S.product (onHom F R S hF p x) (onHom F R S hF q y) := by
  apply S.fromHom_injective
  rw [fromHom_onHom,R.fromHom_product,S.fromHom_product,fromHom_onHom,fromHom_onHom,map_mul]

theorem onHom_comp {q : ℕ} (x : T.Cohomology q) :
    onHom F R S hF q (onHom P T R hP q x) =
      onHom (P.comp F) T S (fun a => comp_aug F P a hF hP) q x := by
  apply S.fromHom_injective
  rw [fromHom_onHom,fromHom_onHom,fromHom_onHom,transport_comp]

include hF in
theorem comparison_product (u : Comparison F R S) {p q : ℕ} {D E : S.cycles} {V W : R.cycles}
    (hV : R.Raises R V.val p) (hW : R.Raises R W.val q)
    (hD : S.Raises S D.val p) (hE : S.Raises S E.val q)
    (h : GradedHomotopic F R S p (u.right V) (u.left D))
    (k : GradedHomotopic F R S q (u.right W) (u.left E)) :
    GradedHomotopic F R S (p+q) (u.right (V*W)) (u.left (D*E)) := by
  apply (square_iff F R S hF u (T := V*W) (D := D*E) (hV.comp hW) (hD.comp hE)).mp
  rw [map_mul,map_mul,map_mul,(square_iff F R S hF u hV hD).mpr h,
    (square_iff F R S hF u hW hE).mpr k]

end
end CharTwo.Bar.Alternate.Restriction
