import CharTwo.SymbolPairConjugacy

/-!
# Independence of the conjugating element

The normalizer of a positive pair acts trivially on the entire torus.
The argument uses all characters in the regular representation, so it also
controls the central directions. Outer isomorphisms are not identified.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

variable {i} {F : G.Flag} {J : H.Flag} [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]

theorem normalizer_fixes (red : H.Reductive) {z : H.Point K}
    (ht : ∀ x, x ∈ J.T.τ.range ↔ z⁻¹*x*z ∈ J.T.τ.range)
    (hb : ∀ x ∈ J.plus, z⁻¹*x*z ∈ J.plus)
    (x : H.Point K) (hx : x ∈ J.T.τ.range) : z⁻¹*x*z = x := by
  let := red.domain
  obtain ⟨d⟩ := J.data_exists red
  obtain ⟨r,s⟩ := root_structure K H red J d
  obtain ⟨w,hw,-⟩ := J.normalizer_action ht
  have he := hw.fixes_all w.injective ((r.spaces s).dense_product r.central)
    ((r.rootGroups s).contracts (r.spaces s).support.positive)
    (fun u hu => unipotents_conj hu (hb _ hu.1))
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨u,hu,ha⟩ := hw t
  rw [hu]
  apply congrArg J.T.τ
  funext j
  rw [← character_unit u j,← ha,he,character_unit]

namespace Alignment

variable (c : i.Alignment F J)

/-- Replacing an isomorphism by an inner translate that preserves the
same pair leaves the pullback of characters unchanged. -/
theorem congr_inner (red : H.Reductive) {j : G.Isomorphism H} (b : j.Alignment F J)
    (z : H.Point K) (e : ∀ x : G.Point K, j.hom.point x = z⁻¹*i.hom.point x*z) :
    c.e = b.e := by
  have ht (y : H.Point K) : y ∈ J.T.τ.range ↔ z⁻¹*y*z ∈ J.T.τ.range := by
    rw [← i.hom_point y,← e,c.torus,b.torus]
  have hb (y : H.Point K) : y ∈ J.plus ↔ z⁻¹*y*z ∈ J.plus := by
    rw [← i.hom_point y,← e,c.positive,b.positive]
  have h : c.e.toLinearMap = b.e.toLinearMap := by
    apply map_unique (K := K)
    intro t
    apply J.T.injective
    rw [← c.pull,← b.pull,e,normalizer_fixes red ht (fun y => (hb y).mp) _
      ((c.torus _).mpr ⟨t,rfl⟩)]
  exact LinearEquiv.ext (fun a => DFunLike.congr_fun h a)

theorem adjust_unique (red : H.Reductive) {g h : H.Point K}
    (p : (i.thenIso (inner g)).Alignment F J)
    (q : (i.thenIso (inner h)).Alignment F J) : p.e = q.e := by
  apply p.congr_inner red q (g⁻¹*h)
  intro x
  change (conjugate h).point (i.hom.point x) =
    (g⁻¹*h)⁻¹*(conjugate g).point (i.hom.point x)*(g⁻¹*h)
  rw [conjugate_at,conjugate_at,mul_inv_rev,inv_inv]
  simp only [mul_assoc,mul_inv_cancel_left]

theorem inner_unique (red : H.Reductive) {E : H.Flag} {g h : H.Point K}
    (p : (inner g).Alignment E J) (q : (inner h).Alignment E J) : p.e = q.e := by
  apply p.congr_inner red q (g⁻¹*h)
  intro x
  change (conjugate h).point x = (g⁻¹*h)⁻¹*(conjugate g).point x*(g⁻¹*h)
  rw [conjugate_at,conjugate_at,mul_inv_rev,inv_inv]
  simp only [mul_assoc,mul_inv_cancel_left]

end Alignment

end
end CharTwo.AffineGroup.Isomorphism
