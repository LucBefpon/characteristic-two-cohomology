import PhaseTwo.OrbitFieldNested

/-! # Strictness and functoriality on all orders of vanishing -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees
open Presentation
variable {E : Type} [Field E] [Algebra K E] [CharP E 2] [IsAlgClosed E]
    {y : Null (G.extendField E)} {U : Ideal G.Cone} {V : Ideal G.Involutions}
    (f : Forms red I J x) (k : Forms red U V y) (h : I ≤ U)
namespace Forms

theorem coneRes_strict (q : ℕ) :
    (f.cone.polynomial q).map (f.coneRes k h).toLinearMap = k.cone.polynomial q := by
  apply Submodule.ext
  intro a
  rw [k.cone.polynomial_lift]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨v,hv,rfl⟩ := (f.cone.polynomial_lift q b).mp hb
    exact ⟨v,hv,rfl⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨_,(f.cone.polynomial_lift q _).mpr ⟨v,hv,rfl⟩,rfl⟩

theorem groupRes_strict
    (q : ℕ) (a : k.group.ring) :
    a ∈ k.group.filtration q ↔
      ∃ b ∈ f.group.filtration q, f.groupRes k h b = a := by
  constructor
  · intro ha
    obtain ⟨t,ht,rfl⟩ := (k.group.order_is_image q a).mp ha
    exact ⟨_,f.group.filtered q t ht,rfl⟩
  rintro ⟨b,hb,rfl⟩
  obtain ⟨t,ht,rfl⟩ := (f.group.order_is_image q b).mp hb
  exact k.group.filtered q t ht

def grRes :
    Gr (f.group.filtration) →ₐ[K] Gr (k.group.filtration) :=
  mapGrAlg (f.groupRes k h) fun q b hb =>
    (f.groupRes_strict k h q _).mpr ⟨b,hb,rfl⟩

theorem grRes_term
    (q : ℕ) (b : f.group.ring) (hb : b ∈ f.group.filtration q) :
    f.grRes k h (term _ q b hb) =
      term (k.group.filtration) q (f.groupRes k h b)
        ((f.groupRes_strict k h q _).mpr ⟨b,hb,rfl⟩) :=
  mapGrAlg_term _ _ hb

theorem grRes_gr (z : G.GrT) :
    f.grRes k h (f.group.fromGr z) = k.group.fromGr z := by
  induction z using gr_induction G.F with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | hom q a ha => rw [GroupForm.fromGr_term,GroupForm.fromGr_term,grRes_term]; rfl

theorem grRes_rational
    {X : G.AlgebraAction (Gr (f.group.filtration))}
    {Y : G.AlgebraAction (Gr (k.group.filtration))}
    (hX : InducedOrder f.group X) (hY : InducedOrder k.group Y) :
    X.Equivariant Y (f.grRes k h) := by
  apply equivariant_action.mpr
  intro u z
  induction z using gr_induction (f.group.filtration) with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | hom q a ha =>
    rw [grRes_term,hX,hY,grRes_term]
    exact term_congr _ (Equivariant.on_rep (f.groupRes_equivariant k h) u a)

theorem symbols_natural
    (z : Gr (f.group.filtration)) :
    k.symbols (f.grRes k h z) = f.coneRes k h (f.symbols z) := by
  obtain ⟨a,rfl⟩ := f.group.fromGr_surj z
  rw [grRes_gr,symbols_apply,symbols_apply,coneRes_ext]


theorem grRes_onto : Function.Surjective (f.grRes k h) := by
  intro b
  obtain ⟨a,rfl⟩ := k.group.fromGr_surj b
  exact ⟨_,f.grRes_gr k h a⟩

end Forms
end
end PhaseTwo.OrbitField
