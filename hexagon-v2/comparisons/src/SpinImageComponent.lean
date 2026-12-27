import SpinImageCover
import SpinClopen
import PhaseTwo.ManuscriptPicardSectionOpen
import PhaseTwo.ManuscriptPicardJacobianDimension
import CharTwo.LocalFiberDimension

/-!
# From a finite cover of the image to a cover of the identity component

An inclusion of the image has injective tangent map. Comparing the dimension
of a smooth source with the tangent bound on the ambient group gives
surjectivity of this inclusion's tangent map. The differential from the
original source itself need not be onto.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.ManuscriptPicard.Unipotent
set_option autoImplicit false
set_option maxHeartbeats 910000
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : AffineGroup K B}
    {π : G.Hom H}

theorem hull_tangent_inj (U : Subgroup (H.Point K)) :
    Function.Injective (Hull.incl U).tangent := by
  intro x y h
  apply Subtype.ext
  apply Dual.ext
  intro b
  obtain ⟨a,rfl⟩ := Hull.onto U b
  exact congrArg (fun v : H.lie => v.val.lin a) h

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [IsDomain A]

theorem image_dim (hs : G.Smooth) (hk : KernelControl π) :
    Module.finrank K G.lie ≤ Module.finrank K (Hull.scheme (image π)).lie := by
  let := Algebra.FiniteType.of_surjective _ (Hull.onto (image π))
  let := Function.Injective.isDomain _ (image_injective π)
  let := (toImage π).pull.toRingHom.toAlgebra
  let : Module.Finite (Hull.Coord (image π)) A := (image_isogeny hk).finite
  let := Algebra.IsIntegral.of_finite (Hull.Coord (image π)) A
  have h₁ := SectionOrbit.group_lower (G := G) hs
  have h₂ : ringKrullDim A ≤ ringKrullDim (Hull.Coord (image π)) := Local.integral_dim_le
  let y : (Hull.scheme (image π)).Point K := 1
  have h₃ := Depth.affine_tangent_bound y.eval
  rw [← (OrbitRank.tangentTranslate y).finrank_eq] at h₃
  exact Nat.cast_le.mp (h₁.trans (h₂.trans h₃))

theorem image_cut (hs : G.Smooth) (hk : KernelControl π)
    (hd : Module.finrank K H.lie ≤ Module.finrank K G.lie) :
    ∃ e : B, Cut (image π) e := by
  let := Algebra.FiniteType.of_surjective _ (Hull.onto (image π))
  let := Function.Injective.isDomain _ (image_injective π)
  let := H.finite_lie
  let := (Hull.scheme (image π)).finite_lie
  have hi := hull_tangent_inj (image π)
  have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    (hd.trans (image_dim hs hk))
  exact clopen ((Hull.scheme (image π)).smooth_of_domain)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi)

theorem image_is_component (hs : G.Smooth) (hk : KernelControl π)
    (hd : Module.finrank K H.lie ≤ Module.finrank K G.lie) :
    image π = component H := by
  obtain ⟨_,he⟩ := image_cut hs hk hd
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact component_hit π x
  intro y hy
  obtain ⟨z,hz⟩ := (Hull.points _ _).mpr (he.in_closure hy)
  obtain ⟨x,rfl⟩ := (image_isogeny hk).point_surjective z
  exact ⟨x,hz⟩

theorem component_isogeny (hs : G.Smooth) (hk : KernelControl π)
    (hd : Module.finrank K H.lie ≤ Module.finrank K G.lie) :
    CentralIsogeny (restrict π) := by
  let := Algebra.FiniteType.of_surjective _ (Hull.onto (component H))
  have hπ : Function.Injective (restrict π).pull := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Hull.onto (component H) x
    apply (Hull.zero_iff _ _).mpr
    intro y hy
    rw [← image_is_component hs hk hd] at hy
    obtain ⟨g,rfl⟩ := hy
    rw [Hom.point_eval,show π.pull a = 0 from hx,map_zero]
  let := Function.Injective.isDomain _ hπ
  exact dominant_isogeny hπ (hk.factor (i := Hull.incl (component H)) (Hom.generic_ext rfl))

theorem component_fppf (hs : G.Smooth) (hk : KernelControl π)
    (hd : Module.finrank K H.lie ≤ Module.finrank K G.lie) :
    Fppf (restrict π).pull.toRingHom :=
  let := Algebra.FiniteType.of_surjective _ (Hull.onto (component H))
  Rep.isogeny_fppf (component_isogeny hs hk hd)

theorem component_on_tests (hs : G.Smooth) (hk : KernelControl π)
    (hd : Module.finrank K H.lie ≤ Module.finrank K G.lie) (x : H.Point R) :
    x ∈ ((Hull.incl (component H)).point (R := R)).range ↔
    ∀ b : B, b^2 = b → x.eval b = (1 : H.Point R).eval b := by
  obtain ⟨_,he⟩ := image_cut hs hk hd
  exact he.test_component (image_is_component hs hk hd).le x

end
end PhaseTwo.ManuscriptLate.SpinComparison
