import CharTwo.VertexClosedImmersion

/-!
# Detecting normal closed immersions on dense field points

Conjugate the two universal points over the product of the ambient and
subgroup schemes. Its factorization through the immersion gives the
conjugation map on the subgroup over every algebra. For reduced groups
over the algebraically closed field, density on both factors suffices
to prove that factorization.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {D : AffineGroup K B}

theorem separating.mixed_ext (hg : G.separating) (hd : D.separating) {s t : A ⊗[K] B}
    (h : ∀ x : G.Point K, ∀ y : D.Point K, productMap x.eval y.eval s = productMap x.eval y.eval t) :
    s = t := by
  have step (x : G.Point K) (y : D.Point K) (z : A ⊗[K] B) :
      x.eval (Bar.FiniteGroup.slice y.eval.toLinearMap z) = productMap x.eval y.eval z := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add,hz,hw]
    | tmul a b =>
      rw [Bar.FiniteGroup.slice_simple,map_smul,smul_eq_mul,productMap_apply_tmul]
      exact mul_comm (y.eval b) (x.eval a)
  exact hd.tensor fun y => hg fun x => (step x y s).trans ((h x y).trans (step x y t).symm)

namespace Hom
variable (f : D.Hom G)

/-- The conjugation morphism G × D → G along f. -/
def universalConjugate : G.Point (A ⊗[K] B) :=
  let g : G.Point (A ⊗[K] B) := ⟨includeLeft⟩
  let x : D.Point (A ⊗[K] B) := ⟨includeRight⟩
  g * f.point x * g⁻¹

theorem universalConjugate_at (g : G.Point S) (x : D.Point S) :
    Point.extend (productMap g.eval x.eval) f.universalConjugate =
      g * f.point x * g⁻¹ := by
  let i : G.Point (A ⊗[K] B) := ⟨includeLeft⟩
  let j : D.Point (A ⊗[K] B) := ⟨includeRight⟩
  let e := productMap g.eval x.eval
  have hi : Point.extend e i = g := Point.ext (AlgHom.ext (product_left _ _))
  have hj : Point.extend e (f.point j) = f.point x :=
    congrArg f.point (show Point.extend e j = x from Point.ext (AlgHom.ext (product_right _ _)))
  change Point.extend e (i * f.point j * i⁻¹) = _
  rw [map_mul,map_mul,map_inv,hi,hj]

theorem schemeNormal_iff :
    f.SchemeNormal ↔ ∃ y : D.Point (A ⊗[K] B), f.point y = f.universalConjugate := by
  constructor
  · intro h
    exact (h (A ⊗[K] B)).conj_mem _ (show f.point (⟨includeRight⟩ : D.Point (A ⊗[K] B)) ∈
      (f.point (R := A ⊗[K] B)).range from ⟨_,rfl⟩) ⟨includeLeft⟩
  rintro ⟨y,hy⟩ S _ _
  constructor
  rintro _ ⟨x,rfl⟩ g
  refine ⟨Point.extend (productMap g.eval x.eval) y,?_⟩
  rw [←f.universalConjugate_at,←hy]
  rfl

theorem ClosedImmersion.normal_iff {f : D.Hom G} (hf : f.ClosedImmersion)
    (hg : G.separating) (hd : D.separating) :
    f.SchemeNormal ↔ (f.point (R := K)).range.Normal := by
  constructor
  · exact fun h => h K
  intro h
  apply f.schemeNormal_iff.mpr
  change f.universalConjugate ∈ (f.point (R := A ⊗[K] B)).range
  apply (hf.points _).mpr
  intro a ha
  change f.universalConjugate.eval a = 0
  apply hg.mixed_ext hd
  intro g x
  rw [map_zero]
  change (Point.extend (productMap g.eval x.eval) f.universalConjugate).eval a = 0
  rw [f.universalConjugate_at]
  obtain ⟨y,hy⟩ := h.conj_mem (f.point x) (show f.point x ∈ (f.point (R := K)).range from ⟨_,rfl⟩) g
  rw [←hy,point_eval,show f.pull a = 0 from ha,map_zero]

end Hom

namespace Hull
variable (H : Subgroup (G.Point K))

theorem immersion : (incl H).ClosedImmersion := onto H

theorem schemeNormal_iff (hd : G.separating) (hc : G.Closed (H : Set (G.Point K))) :
    (incl H).SchemeNormal ↔ H.Normal := by
  rw [(immersion H).normal_iff hd (separating H),rational H hc]

end Hull
end
end CharTwo.AffineGroup
