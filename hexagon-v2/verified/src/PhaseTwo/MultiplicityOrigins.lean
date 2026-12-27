import PhaseTwo.MultiplicityPoint
import PhaseTwo.MultiplicityOrbit

/-!
# The ideals computed on the two closures are precisely those at 1 and 0
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Symbol CharTwo.Extension.TangentAndRees CharTwo.ExtensionA204.FaceAndDoubleRees
open CharTwo.Extension.IntrinsicOrder PhaseTwo.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

abbrev groupVertex (red : G.Reductive) (x : Null G) := nZ (groupIdeal red x)

abbrev lieVertex (red : G.Reductive) (x : Null G) := vertex (tangentMap red x)

def groupProjection (red : G.Reductive) (x : Null G) : A →ₐ[K] GroupCoord red x :=
  (groupRes red x).comp (Inversion.restrict G.σ)

theorem groupProjection_surj (red : G.Reductive) (x : Null G) :
    Function.Surjective (groupProjection red x) :=
  (group_model red x).onto.comp (Inversion.restrict_surjective G.σ)

theorem groupVertex_map (red : G.Reductive) (x : Null G) :
    groupVertex red x = (RingHom.ker G.ε).map (groupProjection red x).toRingHom := by
  rw [groupVertex,nZ,Highest.involutionMaximal,Ideal.map_map]
  rfl

theorem group_rational (red : G.Reductive) (x : Null G) : Rational K (groupVertex red x) := by
  rw [groupVertex_map]
  exact map_rational G.ε _ (groupProjection_surj red x)

theorem group_origin (red : G.Reductive) (x : Null G) :
    ∃ z : GroupCoord red x →ₐ[K] K, z.comp (groupProjection red x) = G.ε ∧
      RingHom.ker z = groupVertex red x := by
  let := coord_domain red x
  have h := proper_of_tangent (groupVertex red x) (tangentMap red x)
  rw [groupVertex_map] at h ⊢
  exact map_point _ _ (groupProjection_surj red x) h

omit [CharP K 2] [IsAlgClosed K] in
theorem gradedQuot_piece {R S : Type} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (m : Ideal R)
    {q : ℕ} {z} (hz : z ∈ piece K m q) :
    gradedQuot f m z ∈ piece K (Ideal.map f.toRingHom m) q := by
  obtain ⟨a,ha,rfl⟩ := mem_piece.mp hz
  rw [gradedQuot_term]
  exact mem_piece.mpr ⟨_,_,rfl⟩

theorem initial_variable (red : G.Reductive) (x : Null G) (i : G.Index) :
    initialMap G (groupIdeal red x) (MvPolynomial.X i) ∈ piece K (groupVertex red x) 1 := by
  apply gradedQuot_piece (groupRes red x) (Highest.involutionMaximal G)
  apply gradedQuot_piece (Inversion.restrict G.σ) G.m
  change G.fromPolynomial (MvPolynomial.X i) ∈ piece K G.m 1
  rw [G.fromPolynomial_X,G.linearSymbol_apply]
  exact mem_piece.mpr ⟨_,_,rfl⟩

theorem polynomial_origin (red : G.Reductive) (x : Null G) (p : G.Q)
    (hp : G.model.atVector 0 p = 0) :
    quotient x.property (G.polyD.restrict p) ∈ lieVertex red x := by
  let I := lieVertex red x
  let q := Ideal.Quotient.mkₐ K I
  let π := (quotient x.property).comp G.polyD.restrict
  have he : q.comp π = (Algebra.ofId K _).comp (G.model.atVector 0) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,G.model.atVector_X,map_zero,Finsupp.zero_apply]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change quotient x.property (G.polyD.restrict (MvPolynomial.X i)) ∈ lieVertex red x
    rw [← embedded]
    exact Ideal.mem_map_of_mem (tangentMap red x).toRingHom
      (mem_high.mpr (Above.of_piece (initial_variable red x i) le_rfl))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (q.comp π) p = 0
  rw [he,AlgHom.comp_apply,hp,map_zero]

theorem lie_origin (red : G.Reductive) (x : Null G) :
    ∃ z : Coord x.property →ₐ[K] K, z.comp (quotient x.property) =
      coneEval 0 G.local_rsq_zero ∧ RingHom.ker z = lieVertex red x := by
  let := coord_domain red x
  let := (tangentMap red x).toRingHom.domain_nontrivial
  let : CharP (tangent red x) 2 := (Algebra.charP_iff K _ 2).mp inferInstance
  have hg : Graded (RingHom.ker (tangentMap red x)) :=
    Graded.of_squares (tangentMap_zero red x)
  refine residual_point _ (vertex_proper (tangentMap_surj red x) hg) _ _
    (quotient_surjective x.property) ?_
  intro a ha
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ a
  exact polynomial_origin red x p ha

end
end PhaseTwo.Multiplicity
