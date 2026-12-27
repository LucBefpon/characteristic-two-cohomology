import CharTwo.VertexOrbitOpenProduct

/-!
# Comparing the two open orbits inside their affine closures

Given i = j σ, the upper open orbit maps into the lower one. If every
square comes from downstairs, this open is exactly the inverse image,
including on arbitrary nonreduced test rings. The morphism between
homogeneous quotients is the restriction of Spec σ.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open AffineGroup
variable {D : Type} [CommRing D] [Algebra K D]
    {i : B →ₐ[K] A} {j : D →ₐ[K] A} {σ : B →ₐ[K] D}

theorem Covers.squares {p q : D →ₐ[K] S} {U : Set D} (h : Covers p U)
    (he : ∀ s : D, p s ^ 2 = q s ^ 2) : Covers q U := by
  apply Ideal.radical_eq_top.mp
  apply top_unique
  rw [←show Ideal.span (p '' U) = ⊤ from h]
  apply Ideal.span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨2,by rw [he,sq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s,hs,rfl⟩)⟩

variable [Algebra.FiniteType K A] [IsDomain A]

theorem covers_down [Algebra.FiniteType K D] (e : j.comp σ = i)
    (h : Covers i (charts i)) (hj : Function.Injective j) (k : Covers j (charts j))
    {p : D →ₐ[K] S} (hp : Covers p (charts j)) : Covers (p.comp σ) (charts i) := by
  obtain ⟨T,_,_,u,v,hu,hv⟩ := exists_cartesian hj k hp
  apply hu.detect
  have he : u.comp (p.comp σ) = v.comp i := by
    rw [←e]
    exact congrArg (fun f : D →ₐ[K] T => f.comp σ) hv.square
  rw [he]
  exact h.comp v

theorem covers_up [Algebra.FiniteType K B] (e : j.comp σ = i) (sq : Local.Squares σ.toRingHom)
    (hi : Function.Injective i) (h : Covers i (charts i)) (k : Covers j (charts j))
    {p : D →ₐ[K] S} (hp : Covers (p.comp σ) (charts i)) : Covers p (charts j) := by
  obtain ⟨T,_,_,u,v,hu,hv⟩ := exists_cartesian hi h hp
  apply hu.detect
  apply (k.comp v).squares
  intro d
  obtain ⟨b,hb⟩ := sq d
  change σ b = d^2 at hb
  rw [←map_pow,←map_pow,←hb]
  exact (congrArg (fun f : B →ₐ[K] A => v (f b)) e).trans (DFunLike.congr_fun hv.square.symm b)

variable [Algebra.FiniteType K D]

theorem covers_triangle [Algebra.FiniteType K B] (e : j.comp σ = i) (sq : Local.Squares σ.toRingHom)
    (hi : Function.Injective i) (h : Covers i (charts i))
    (hj : Function.Injective j) (k : Covers j (charts j)) (p : D →ₐ[K] S) :
    Covers (p.comp σ) (charts i) ↔ Covers p (charts j) :=
  ⟨covers_up e sq hi h k,covers_down e h hj k⟩

def comparison (e : j.comp σ = i) (h : Covers i (charts i))
    (hj : Function.Injective j) (k : Covers j (charts j)) :
    Morphism (represented K (charts j)) (represented K (charts i)) where
  app p := ⟨p.val.comp σ,covers_down e h hj k p.property⟩
  nat _ _ := rfl

theorem triangle {G : AffineGroup K A} (X : G.AlgebraAction B) (y : B →ₐ[K] K)
    (Y : G.AlgebraAction D) (z : D →ₐ[K] K)
    (e : (Y.orbitAt z).comp σ = X.orbitAt y)
    (h : Covers (X.orbitAt y) (charts (X.orbitAt y)))
    (hj : Function.Injective (Y.orbitAt z)) (k : Covers (Y.orbitAt z) (charts (Y.orbitAt z))) :
    (comparison e h hj k).comp (projection Y z k) = projection X y h := by
  apply Morphism.ext
  intro S _ _ g
  exact Subtype.ext (congrArg (fun f => g.eval.comp f) e)

end
end CharTwo.OrbitOpen
