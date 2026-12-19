import CharTwo.TorusSymbol
import CharTwo.VertexInjPolynomial

/-! # Theorem A for tori in arbitrary rank -/
namespace CharTwo
noncomputable section
set_option autoImplicit false
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

theorem scalar_ring [Nontrivial R] [Algebra.FiniteType K R]
    (h : Function.Surjective (algebraMap K R)) : RingConclusion K R := by
  let e := RingEquiv.ofBijective (algebraMap K R) ⟨(algebraMap K R).injective,h⟩
  exact ⟨inferInstance, Function.Injective.isDomain e.symm e.symm.injective,
    IsIntegrallyClosed.of_equiv e, Algebra.FiniteType.isNoetherianRing K R,
    0, Vertex.Injective.field_quotient h R⟩

variable [CharP K 2] [IsAlgClosed K]

theorem scalar_squares [IsReduced S] (f : R →ₐ[K] S)
    (h : Function.Surjective (algebraMap K R)) (hs : ∀ y : S, ∃ x, f x = y ^ 2) :
    Function.Surjective f := by
  intro y
  rcases subsingleton_or_nontrivial S with ht | ht
  · exact ⟨0,Subsingleton.elim _ _⟩
  let := CharP.of_ringHom_of_ne_zero (algebraMap K S) 2 (by decide)
  obtain ⟨x,hx⟩ := hs y
  obtain ⟨k,rfl⟩ := h x
  obtain ⟨c,rfl⟩ := IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2)
  refine ⟨algebraMap K R c, frobenius_inj S 2 ?_⟩
  rw [frobenius_def, frobenius_def, ← hx, map_pow, map_pow]

namespace AffineGroup.Torus
variable {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {r : ℕ} (T : G.Torus r) (full : Function.Surjective T.τ)
include full

/-- The comparison, actions, symbol formula and ring properties for
a smooth group whose chart by a split torus covers its geometric points. -/
theorem theoremA (s : G.Smooth) : G.TheoremAAt s := by
  have sep := G.separating_of_smooth s
  let := G.H_finiteType
  let := G.T_finiteType
  let : Nontrivial G.H := Bar.nontrivial_cup K G.Aug
  let : Nontrivial G.T := G.tateCounit.toRingHom.domain_nontrivial
  have hc := T.cup_scalar full sep
  have ht := T.tate_scalar full sep
  have h := scalar_ring hc
  have t := scalar_ring ht
  let : IsReduced G.Cone := G.polyD.cone_reduced
  let : IsReduced G.Involutions := Inversion.locus_reduced G.σ
  refine AInputs.assemble ⟨?_,?_,⟨T.symbolIso full sep s⟩,h.domain,t.domain,
    h.normal,t.normal,h.gorenstein,t.gorenstein⟩
  · intro y
    obtain ⟨x,hx⟩ := scalar_squares G.evalH hc G.evalH_squares y.val
    exact ⟨x,Subtype.ext hx⟩
  · intro y
    obtain ⟨x,hx⟩ := scalar_squares G.evalT ht G.evalT_squares y.val
    exact ⟨x,Subtype.ext hx⟩

end AffineGroup.Torus
end
end CharTwo
