import CharTwo.VertexStageRegular

/-!
# Rational representations from regular orbit maps

Separation by field points is used exactly to turn identities of
specializations into tensor identities, including coassociativity.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open AffineGroup Bar.FiniteGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem rational (hd : G.separating) (π : G.Point K →* Module.End K M)
    (h : ∀ x, Regular (fun g => π g x)) :
    ∃! V : G.Representation M, ∀ g x, Representation.onPoints V g x = π g x := by
  choose t ht using h
  let ρ : M →ₗ[K] M ⊗[K] A := {
    toFun := t
    map_add' := fun x y => hd.tensor fun g => by simp only [map_add,ht]
    map_smul' := fun c x => hd.tensor fun g => by
      simp only [map_smul,ht,RingHom.id_apply] }
  have e (g : G.Point K) (x : M) :
      Bar.FiniteGroup.slice (G.pointDual g).lin (ρ x) = π g x := ht x g
  let V : G.Representation M := {
    coact := ρ
    counit := fun x => (e 1 x).trans (by rw [map_one,one_apply_eq_self])
    coassoc := fun x => by
      apply hd.tensor
      intro b
      apply hd.tensor
      intro a
      change Bar.FiniteGroup.slice (G.pointDual a).lin (Bar.FiniteGroup.slice
        (G.pointDual b).lin (TensorProduct.map ρ LinearMap.id (ρ x))) =
        Bar.FiniteGroup.slice (G.pointDual a).lin (Bar.FiniteGroup.slice
        (G.pointDual b).lin ((TensorProduct.assoc K M A A).symm
          (TensorProduct.map LinearMap.id G.Δ.toLinearMap (ρ x))))
      rw [Bar.FiniteGroup.slice_map,e,e,slice_coproduct,← map_mul,e,map_mul]
      rfl }
  exact ⟨V,e,fun Y hY => Representation.equals_on_points hd fun g x => (hY g x).trans (e g x).symm⟩

theorem test (hd : G.separating) (V : G.Representation M) (W : G.Representation N)
    (f : M →ₗ[K] N) (h : ∀ g x, Representation.onPoints W g (f x) =
      f (Representation.onPoints V g x)) : Representation.TestMap V W f :=
  (Representation.intertwines_test _ _ _).mp ((Representation.intertwines_points hd _ _ _).mpr h)

end
end CharTwo.Canonical.Stage
