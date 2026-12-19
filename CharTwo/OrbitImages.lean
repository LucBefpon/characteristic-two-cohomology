import CharTwo.OrbitRoots
import CharTwo.TheoremA

/-!
# The last step of evaluation by orbits

The lower bound is surjectivity onto the squares of the right stabilizer
invariants. The upper bound follows from Frobenius factorization. The
injectivity condition concerns the given orbit alone. It implies density
as soon as all coordinate squares occur. These statements apply to both
rows of the table in the orbit section.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}

namespace AlgebraAction
variable (X : G.AlgebraAction B) (y : B →ₐ[K] K) (f : C →ₐ[K] X.firstInvariants)

structure OrbitBounds : Prop where
  detect : Function.Injective (X.pullOrbit y f)
  lower : ∀ a ∈ G.rightInvariants (X.stabilizer y), a^2 ∈ (X.pullOrbit y f).range

theorem orbitAt_injective [IsReduced B] (detect : Function.Injective (X.pullOrbit y f))
    (sq : ∀ b : B, ∃ x, (f x).val = b^2) : Function.Injective (X.orbitAt y) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨x, hx⟩ := sq b
  have hx' : x = 0 := by
    apply detect
    rw [pullOrbit_apply, hx, map_pow, hb, map_zero, zero_pow (by decide : 2 ≠ 0)]
  exact eq_zero_of_pow_eq_zero (n := 2) (by rw [← hx, hx', map_zero]; rfl)

namespace OrbitBounds
variable {X y f} (h : X.OrbitBounds y f)
include h

theorem domain [IsDomain A] : IsDomain C :=
  Function.Injective.isDomain (X.pullOrbit y f) h.detect

theorem injective : Function.Injective f :=
  fun _ _ he => h.detect (congrArg (fun z : X.firstInvariants => X.orbitAt y z.val) he)

variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] (s : G.Smooth)

include s in
theorem surjective [IsReduced B] (sq : ∀ b : B, ∃ x, (f x).val = b^2) :
    Function.Surjective f := by
  intro a
  obtain ⟨b,hb,he⟩ := X.orbitAt_root y s a.property
  obtain ⟨x,hx⟩ := (AlgHom.mem_range _).mp (h.lower b hb)
  exact ⟨x, Subtype.ext (X.orbitAt_injective y f h.detect sq (hx.trans he))⟩

theorem root_range : (X.orbitRoot y f s).range = G.rightInvariants (X.stabilizer y) := by
  ext a
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact X.orbitRoot_invariant y f s x
  · intro ha
    let := s.reduced
    let := G.coordinate_char
    obtain ⟨x,hx⟩ := (AlgHom.mem_range _).mp (h.lower a ha)
    refine ⟨Untwist.of K C x, frobenius_inj A 2 ?_⟩
    exact (X.orbitRoot_sq y f s (Untwist.of K C x)).trans hx

def rootEquiv (h : X.OrbitBounds y f) (s : G.Smooth) :
    Untwist K C ≃ₐ[K] G.rightInvariants (X.stabilizer y) :=
  (AlgEquiv.ofInjective (X.orbitRoot y f s) (X.orbitRoot_injective y f s h.detect)).trans
    (Subalgebra.equivOfEq _ _ (h.root_range s))

theorem rootEquiv_apply (x : Untwist K C) : (h.rootEquiv s x).val = X.orbitRoot y f s x := rfl

include s in
theorem normal [IsDomain A] [IsIntegrallyClosed A] : IsIntegrallyClosed C := by
  let := G.rightInvariants_normal (X.stabilizer y)
  exact IsIntegrallyClosed.of_equiv (((Untwist.of K C).trans (h.rootEquiv s).toRingEquiv).symm)

end OrbitBounds
end AlgebraAction

variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K]

/-- Assembly for the algebraically closed case from the orbit, symbol,
and duality steps. The normality of the ambient algebra follows from
the group hypotheses and is not a separate input. -/
theorem Reductive.assemble_orbits (h : G.Reductive) {y : G.Cone →ₐ[K] K}
    {z : G.Involutions →ₐ[K] K}
    (hn : (G.coneAction h.smooth).OrbitBounds y (G.evalHFirst h.smooth))
    (hi : (G.involutionAction h.smooth).OrbitBounds z (G.evalTFirst h.smooth))
    (e : G.SymbolIso h.smooth) (gh : Gorenstein G.H) (gt : Gorenstein G.T) :
    G.TheoremAAt h.smooth := by
  let := h.domain
  let := h.normal
  let := G.polyD.cone_reduced
  let := Inversion.locus_reduced G.σ
  apply AInputs.assemble
  exact ⟨hn.surjective h.smooth G.evalH_squares, hi.surjective h.smooth G.evalT_squares,
    ⟨e⟩, hn.domain, hi.domain, hn.normal h.smooth, hi.normal h.smooth, gh, gt⟩

end
end CharTwo.AffineGroup
