import CharTwo.ExampleGL2
import CharTwo.ExamplePGL2Cotner
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Axiom audit and concrete instantiations for `GL₂` (`ex:sl2`) and Cotner's `PGL₂` involution locus

Verifies:
1. Concrete instantiations at `ZMod 2` (finite characteristic-2 field) and
   `AlgebraicClosure (ZMod 2)` (algebraically closed characteristic-2 field) for both
   Part 1 (`CharTwo.GL2`) and Part 2 (`CharTwo.PGL2.Cotner`).
2. `#print axioms` on every main declaration of both formalizations, confirming dependence
   solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace CharTwo.ExampleGL2Audit
set_option autoImplicit false

/-- Concrete instantiation of `GL₂` Theorem A, central morphism kernels, and pullback
compatibility over `𝔽₂ = ZMod 2`. -/
theorem gl2_zmod2 :
    (∀ (R : Type) [CommRing R] [Algebra (ZMod 2) R],
      ((CharTwo.GL2.isogeny (ZMod 2)).point (R := R)).ker =
        ((CharTwo.GL2.diagMuTwo (ZMod 2)).point (R := R)).range) ∧
    (∀ (R : Type) [CommRing R] [Algebra (ZMod 2) R],
      ((CharTwo.GL2.toPGL (ZMod 2)).point (R := R)).ker =
        ((CharTwo.GL2.centerGm (ZMod 2)).point (R := R)).range) ∧
    CharTwo.GL2.invariants (ZMod 2) = CharTwo.squares (ZMod 2) (CharTwo.GL2.N (ZMod 2)) ∧
    IsIntegrallyClosed (CharTwo.GL2.N (ZMod 2)) :=
  ⟨fun _ _ _ => CharTwo.GL2.isogeny_kernel_eq_range (ZMod 2),
    fun _ _ _ => CharTwo.GL2.toPGL_kernel_eq_range (ZMod 2),
    CharTwo.GL2.invariants_eq_squares (ZMod 2),
    CharTwo.GL2.cone_normal (ZMod 2)⟩

/-- Concrete instantiation of `GL₂` Theorem B, standard flag root datum, `t₀ = 1`, `f = 0`,
and `cor:squares` over `AlgebraicClosure (ZMod 2)`. -/
theorem gl2_algClosure :
    let K := AlgebraicClosure (ZMod 2)
    (CharTwo.GL2.stdData K).roots = {CharTwo.GL2.α₀} ∧
    (CharTwo.GL2.stdData K).coroot CharTwo.GL2.α₀ = CharTwo.GL2.α₀ ∧
    (CharTwo.GL2.stdData K).t₀ = 1 ∧
    (CharTwo.GL2.stdData K).f = 0 ∧
    (CharTwo.GL2.stdData K).N = 1 ∧
    (CharTwo.GL2.stdData K).r = 1 ∧
    (CharTwo.GL2.stdData K).D = 2 := by
  let K := AlgebraicClosure (ZMod 2)
  exact ⟨CharTwo.GL2.stdData_roots K, CharTwo.GL2.stdData_coroot K,
    (CharTwo.GL2.stdData_orbit_invariants K).1, (CharTwo.GL2.stdData_orbit_invariants K).2,
    CharTwo.GL2.stdData_N K, CharTwo.GL2.stdData_r K, CharTwo.GL2.stdData_D K⟩

/-- Concrete instantiation of Cotner's `PGL₂` involution locus calculation over `𝔽₂ = ZMod 2`. -/
theorem cotner_zmod2 :
    letI := CharTwo.PGL2.finite_type (ZMod 2)
    letI := CharTwo.PGL2.Cotner.involutions_domain (ZMod 2)
    letI := CharTwo.PGL2.Cotner.cone_domain (ZMod 2)
    Nonempty ((CharTwo.PGL2.group (ZMod 2)).Involutions ≃ₐ[ZMod 2]
      CharTwo.PGL2.Cotner.ProjComplement (ZMod 2)) ∧
    CharTwo.PGL2.Cotner.SmoothAlgebra (ZMod 2) (CharTwo.PGL2.group (ZMod 2)).Involutions ∧
    IsIntegrallyClosed (CharTwo.PGL2.group (ZMod 2)).Involutions ∧
    ringKrullDim (CharTwo.PGL2.group (ZMod 2)).Involutions = 2 ∧
    Nonempty (ClassGroup (CharTwo.PGL2.group (ZMod 2)).Involutions ≃* Multiplicative (ZMod 2)) ∧
    Subsingleton (ClassGroup (CharTwo.PGL2.group (ZMod 2)).Cone) ∧
    ¬ Nonempty ((CharTwo.PGL2.group (ZMod 2)).Involutions ≃ₐ[ZMod 2]
      (CharTwo.PGL2.group (ZMod 2)).Cone) := by
  let := CharTwo.PGL2.finite_type (ZMod 2)
  let := CharTwo.PGL2.Cotner.involutions_domain (ZMod 2)
  let := CharTwo.PGL2.Cotner.cone_domain (ZMod 2)
  obtain ⟨_, _, hiso, _, hnorm, hsmooth, hdim, hcg, hsub, _, hnot⟩ :=
    CharTwo.PGL2.Cotner.cotner_example (ZMod 2)
  exact ⟨hiso, hsmooth, hnorm, hdim, hcg, hsub, hnot⟩

/-- Concrete instantiation of Cotner's `PGL₂` involution locus over `AlgebraicClosure (ZMod 2)`. -/
theorem cotner_algClosure :
    let K := AlgebraicClosure (ZMod 2)
    letI := CharTwo.PGL2.finite_type K
    ¬ Nonempty ((CharTwo.PGL2.group K).Involutions ≃ₐ[K] (CharTwo.PGL2.group K).Cone) :=
  CharTwo.PGL2.Cotner.involutions_not_iso_cone (AlgebraicClosure (ZMod 2))

end CharTwo.ExampleGL2Audit

/-! ### Part 1: `GL₂` (`CharTwo.GL2`) axiom checks -/

-- Coordinates, group scheme, reductivity
#print axioms CharTwo.GL2.coordinates
#print axioms CharTwo.GL2.points
#print axioms CharTwo.GL2.σ_entries
#print axioms CharTwo.GL2.σ_det
#print axioms CharTwo.GL2.smooth
#print axioms CharTwo.GL2.connected
#print axioms CharTwo.GL2.trivial_radical
#print axioms CharTwo.GL2.noncommutative
#print axioms CharTwo.GL2.reductive
#print axioms CharTwo.GL2.domain

-- Central isogeny `SL₂ × G_m → GL₂` and central quotient `GL₂ → PGL₂`
#print axioms CharTwo.GL2.isogeny
#print axioms CharTwo.GL2.isogeny_kernel
#print axioms CharTwo.GL2.isogeny_kernel_eq_range
#print axioms CharTwo.GL2.toPGL
#print axioms CharTwo.GL2.toPGL_kernel
#print axioms CharTwo.GL2.toPGL_kernel_eq_range
#print axioms CharTwo.GL2.central_morphisms

-- Lie algebra `gl₂`, differential, reduced restricted nullcone `N_{GL₂}`
#print axioms CharTwo.GL2.lie
#print axioms CharTwo.GL2.dimension
#print axioms CharTwo.GL2.lie_square
#print axioms CharTwo.GL2.coneToSL
#print axioms CharTwo.GL2.radical
#print axioms CharTwo.GL2.coneEquivEven
#print axioms CharTwo.GL2.cone_domain
#print axioms CharTwo.GL2.cone_normal

-- Cohomology `H_{GL₂}`, `FirstExt_{GL₂}`, `GrT_{GL₂}`, `H_{GL₂} = k[N_{GL₂}]²`, Tate ring `T_{GL₂}`
#print axioms CharTwo.GL2.invariants_eq_squares
#print axioms CharTwo.GL2.pullN_toPGL_invariants
#print axioms CharTwo.GL2.cohomology
#print axioms CharTwo.GL2.cup
#print axioms CharTwo.GL2.graded
#print axioms CharTwo.GL2.degree
#print axioms CharTwo.GL2.no_odd
#print axioms CharTwo.GL2.cup_degree
#print axioms CharTwo.GL2.cup_no_odd
#print axioms CharTwo.GL2.graded_degree
#print axioms CharTwo.GL2.toSL_pullExt
#print axioms CharTwo.GL2.toSL_pullH
#print axioms CharTwo.GL2.isogeny_pullExt
#print axioms CharTwo.GL2.isogeny_pullH
#print axioms CharTwo.GL2.tate
#print axioms CharTwo.GL2.order
#print axioms CharTwo.GL2.no_odd_steps
#print axioms CharTwo.GL2.toSL_pullT
#print axioms CharTwo.GL2.isogeny_pullT
#print axioms CharTwo.GL2.dimensions

-- Root datum, standard flag, `t₀ = 1`, `f = 0`, `cor:squares`, Theorem B
#print axioms CharTwo.GL2.stdTorus
#print axioms CharTwo.GL2.stdTorus_maximal
#print axioms CharTwo.GL2.stdFlag
#print axioms CharTwo.GL2.stdData
#print axioms CharTwo.GL2.stdData_roots
#print axioms CharTwo.GL2.stdData_coroot
#print axioms CharTwo.GL2.stdData_w0
#print axioms CharTwo.GL2.stdData_mem_Γ
#print axioms CharTwo.GL2.stdData_mem_Λ
#print axioms CharTwo.GL2.stdData_N
#print axioms CharTwo.GL2.stdData_r
#print axioms CharTwo.GL2.stdData_D
#print axioms CharTwo.GL2.stdData_orbit_invariants
#print axioms CharTwo.GL2.theoremB
#print axioms CharTwo.GL2.theoremB_scheme
#print axioms CharTwo.GL2.rank
#print axioms CharTwo.GL2.D_eq
#print axioms CharTwo.GL2.r_eq
#print axioms CharTwo.GL2.cor_squares
#print axioms CharTwo.GL2.f_eq_zero
#print axioms CharTwo.GL2.t0_eq_one
#print axioms CharTwo.GL2.orbit_arrow_ranks
#print axioms CharTwo.GL2.canonical
#print axioms CharTwo.GL2.scheme_pairs_iff
#print axioms CharTwo.GL2.exampleA
#print axioms CharTwo.GL2.exampleA_natural
#print axioms CharTwo.GL2.exampleB

/-! ### Part 2: Cotner's `PGL₂` involution locus (`CharTwo.PGL2.Cotner`) axiom checks -/

#print axioms CharTwo.PGL2.Cotner.cayley_hamilton
#print axioms CharTwo.PGL2.Cotner.sq_eq_det_iff_trace_zero
#print axioms CharTwo.PGL2.Cotner.sq_scalar_iff_trace_zero
#print axioms CharTwo.PGL2.Cotner.fromGL_involution_iff
#print axioms CharTwo.PGL2.Cotner.fromGL_involution_of_trace_zero
#print axioms CharTwo.PGL2.Cotner.nonreduced_counterexample
#print axioms CharTwo.PGL2.Cotner.involutionProjEquiv
#print axioms CharTwo.PGL2.Cotner.proj_domain
#print axioms CharTwo.PGL2.Cotner.proj_normal
#print axioms CharTwo.PGL2.Cotner.proj_smooth
#print axioms CharTwo.PGL2.Cotner.proj_dim
#print axioms CharTwo.PGL2.Cotner.involutions_domain
#print axioms CharTwo.PGL2.Cotner.involutions_normal
#print axioms CharTwo.PGL2.Cotner.involutions_smooth
#print axioms CharTwo.PGL2.Cotner.involutions_dim
#print axioms CharTwo.PGL2.Cotner.conic_irreducible
#print axioms CharTwo.PGL2.Cotner.conic_prime
#print axioms CharTwo.PGL2.Cotner.loc_unit_even_deg
#print axioms CharTwo.PGL2.Cotner.ufd_invertible_principal
#print axioms CharTwo.PGL2.Cotner.ufd_classGroup_subsingleton
#print axioms CharTwo.PGL2.Cotner.loc_invertible_principal
#print axioms CharTwo.PGL2.Cotner.lineIdeal_sq
#print axioms CharTwo.PGL2.Cotner.lineIdeal_map_loc
#print axioms CharTwo.PGL2.Cotner.lineIdeal_not_principal
#print axioms CharTwo.PGL2.Cotner.proj_invertible_dichotomy
#print axioms CharTwo.PGL2.Cotner.lineClass_ne_one
#print axioms CharTwo.PGL2.Cotner.lineClass_sq
#print axioms CharTwo.PGL2.Cotner.proj_classGroup_equiv
#print axioms CharTwo.PGL2.Cotner.classGroupRingEquiv
#print axioms CharTwo.PGL2.Cotner.involutions_classGroup_equiv
#print axioms CharTwo.PGL2.Cotner.cone_classGroup_subsingleton
#print axioms CharTwo.PGL2.Cotner.involutions_not_iso_cone_ring
#print axioms CharTwo.PGL2.Cotner.involutions_not_iso_cone
#print axioms CharTwo.PGL2.Cotner.cotner_example

-- Concrete instantiation checks
#print axioms CharTwo.ExampleGL2Audit.gl2_zmod2
#print axioms CharTwo.ExampleGL2Audit.gl2_algClosure
#print axioms CharTwo.ExampleGL2Audit.cotner_zmod2
#print axioms CharTwo.ExampleGL2Audit.cotner_algClosure
