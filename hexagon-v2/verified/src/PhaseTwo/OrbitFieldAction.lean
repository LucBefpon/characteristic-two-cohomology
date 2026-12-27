import PhaseTwo.OrbitFieldFace
import CharTwo.ComparisonActions

/-!
# Rational actions on invariant restrictions

The coaction on an image is uniquely determined by its inclusion in the
coordinate ring, even over a finite field.
-/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
variable {C D : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {Z : G.AlgebraAction D}
    {f : B →ₐ[K] C} {g : C →ₐ[K] D}

theorem equiv_comp (hf : X.Equivariant Y f) (hg : Y.Equivariant Z g) :
    X.Equivariant Z (g.comp f) := by
  apply equivariant_action.mpr
  intro u b
  rw [AlgHom.comp_apply,hg.on_rep,hf.on_rep,AlgHom.comp_apply]

theorem descend_equiv {k : B →ₐ[K] D} (hf : X.Equivariant Y f) (hk : X.Equivariant Z k)
    (hs : Function.Surjective f) (he : ∀ b, g (f b) = k b) : Y.Equivariant Z g := by
  apply equivariant_action.mpr
  intro u c
  obtain ⟨b,rfl⟩ := hs c
  rw [he,hk.on_rep,hf.on_rep,he]

theorem invariant_action {t : B →ₐ[K] Y.firstInvariants} (hs : Function.Surjective t)
    (h : X.Equivariant Y (Y.firstInvariants.val.comp t)) :
    ∃! V : G.AlgebraAction Y.firstInvariants, V.Equivariant Y Y.firstInvariants.val ∧
      X.Equivariant V t := by
  have ht : ∀ u, ∀ y : Y.firstInvariants, Y.rep.action u y.val ∈ Y.firstInvariants.val.range := by
    intro u y
    obtain ⟨b,rfl⟩ := hs y
    exact ⟨t (X.rep.action u b),(h.on_rep u b).symm⟩
  obtain ⟨V,hV⟩ := AlgebraAction.exists_of_injective Y Y.firstInvariants.val
    (fun _ _ h => Subtype.ext h) ht
  refine ⟨V,⟨hV,equivariant_action.mpr ?_⟩,fun _ hu => equal_of_inclusion hu.1 hV⟩
  exact fun u b => Subtype.ext ((hV.on_rep u (t b)).symm.trans (h.on_rep u b))

theorem invariant_map {t : B →ₐ[K] Y.firstInvariants} {v : B →ₐ[K] Z.firstInvariants}
    (hs : Function.Surjective t) (hu : Function.Surjective v)
    (he : ∀ b, t b = 0 ↔ v b = 0)
    (ht : X.Equivariant Y (Y.firstInvariants.val.comp t))
    (hv : X.Equivariant Z (Z.firstInvariants.val.comp v)) :
    ∃ W : G.AlgebraAction Y.firstInvariants, ∃ U : G.AlgebraAction Z.firstInvariants,
      W.Equivariant Y Y.firstInvariants.val ∧ U.Equivariant Z Z.firstInvariants.val ∧
      X.Equivariant W t ∧ X.Equivariant U v ∧
      ∃! e : Y.firstInvariants ≃ₐ[K] Z.firstInvariants, W.Equivariant U e.toAlgHom ∧
        U.Equivariant W e.symm.toAlgHom ∧ ∀ b, e (t b) = v b := by
  obtain ⟨W,⟨hw,ht'⟩,_⟩ := invariant_action hs ht
  obtain ⟨U,⟨hz,hv'⟩,_⟩ := invariant_action hu hv
  obtain ⟨e,he'⟩ := Orbit.equiv_quotients hs hu he
  refine ⟨W,U,hw,hz,ht',hv',e,⟨descend_equiv ht' hv' hs he',descend_equiv hv' ht' hu ?_,he'⟩,?_⟩
  · intro b
    rw [← he']
    exact e.symm_apply_apply _
  intro r hr
  apply AlgEquiv.ext
  intro y
  obtain ⟨b,rfl⟩ := hs y
  rw [hr.2.2,he']

end
end PhaseTwo.OrbitField
