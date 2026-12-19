import CharTwo.ScalarTorus
import CharTwo.ScalarCascade
import CharTwo.ScalarAssemble

/-!
# Field descent using transport of the polynomial cascade

For nonempty root systems one and the same cascade product detects
both geometric reductions. The torus case uses the constant arc. No
classification of forms of reductive groups or external descent
theorem is needed.
-/
namespace CharTwo
open AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

namespace AffineGroup
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A) (red : G.Reductive)
    (L : Type) [Field L] [CharP L 2] [Algebra K L] [IsAlgClosed L] [Normal K L]

include red in
theorem scalar_reduced (F : (G.extendField L).Flag) (d : F.Data)
    (h : ∀ (p : d.RootGroups) (h : p.Strong),
      p.RootSpaces → d.NoDouble → Scalar.Transportable (G := G) (p.curve h)) :
    IsReduced (L ⊗[K] G.Cone) ∧ IsReduced (L ⊗[K] G.Involutions) := by
  let r := red.extendField L
  let := r.domain
  obtain ⟨rank,hr⟩ := root_structure L (G.extendField L) r F d
  rcases d.roots.eq_empty_or_nonempty with he|hn
  · exact Scalar.torus_reduced G L red.smooth (rank.toral r he)
  let p := rank.rootGroups hr
  have hs : p.RootSpaces := rank.spaces hr
  let strong := hs.support.strong p
  obtain ⟨hc,hi⟩ := rank.scalar_orbits r hn strong hs hr
  exact (h p strong hs hr).reduced red.smooth hc hi

end AffineGroup

theorem TheoremA.fields_of_transport (closed : TheoremA) (choices : RootDataExistence)
    (h : ∀ (K : Type) [Field K] [CharP K 2] {A : Type} [CommRing A] [Algebra K A]
      [Algebra.FiniteType K A] (G : AffineGroup K A), G.Reductive →
      ∀ (F : (G.extendField (AlgebraicClosure K)).Flag) (d : F.Data)
        (p : d.RootGroups) (h : p.Strong),
        p.RootSpaces → d.NoDouble → Scalar.Transportable (G := G) (p.curve h)) :
    TheoremAFields := by
  apply closed.fields
  intro K _ _ A _ _ _ G red
  let L := AlgebraicClosure K
  obtain ⟨⟨F⟩,hd⟩ := choices L (G.extendField L) (red.extendField L)
  obtain ⟨d⟩ := hd F
  exact G.scalar_reduced red L F d (h K G red F d)

end
end CharTwo
