import CharTwo.VertexOrbitStabilizer
import CharTwo.OrbitDensity
import CharTwo.LocalSpectrum

/-!
# The image chain and the topology of an orbit row

All inclusions and equalities are in the same ambient coordinate ring
K[G]. The set in the density assertion consists of the kernels at the
actual Borel translates, viewed in the prime spectrum of the locus.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B C S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing S] [Algebra K S] {G : AffineGroup K A}

namespace AlgebraAction
variable (X : G.AlgebraAction B) (y : B →ₐ[K] K) (F : G.Flag)

/-- Vanishing on the entire Borel orbit detects a regular function. -/
def BorelDetects : Prop :=
  ∀ b : B, (∀ g ∈ F.plus, g.eval (X.orbitAt y b) = 0) → b = 0

/-- The rational Borel orbit, as a subset of the spectrum of the locus. -/
def borelPoints : Set (PrimeSpectrum B) :=
  Set.range (fun g : F.plus =>
    (⟨RingHom.ker (g.val.eval.comp (X.orbitAt y)),RingHom.ker_isPrime _⟩ : PrimeSpectrum B))

variable {X y F}

theorem BorelOrbit.detects (h : X.BorelOrbit y F) : X.BorelDetects y F := by
  intro b hb
  apply h b
  intro u hu t ht
  rw [←F.opposite] at ht
  exact hb _ (F.plus.mul_mem (F.plus.inv_mem hu.1) (F.plus.inv_mem ht.1))

theorem BorelDetects.dense (h : X.BorelDetects y F) : Dense (X.borelPoints y F) := by
  have he : PrimeSpectrum.vanishingIdeal (X.borelPoints y F) = ⊥ := by
    apply bot_unique
    intro b hb
    apply Ideal.mem_bot.mpr
    apply h b
    intro g hg
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hb _ (Set.mem_range_self (⟨g,hg⟩ : F.plus))
  rw [dense_iff_closure_eq,←PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,he,
    PrimeSpectrum.zeroLocus_bot]

theorem BorelDetects.injective (h : X.BorelDetects y F) : Function.Injective (X.orbitAt y) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  exact h b fun g _ => by rw [hb,map_zero]

/-- Squares here mean actual squares of functions. -/
def squareSet (R : Subalgebra K A) : Set A := {a | ∃ b ∈ R, b^2 = a}

/-- One row of the orbit theorem. The subgroup scheme in the invariance
test is cut out by the radical of the scheme-theoretic fibre. -/
structure OrbitRow (X : G.AlgebraAction B) (y : B →ₐ[K] K)
    (f : C →ₐ[K] X.firstInvariants) (F : G.Flag) (D : ℕ) : Prop where
  domain : IsDomain B
  irreducible : IrreducibleSpace (PrimeSpectrum B)
  dimension : ringKrullDim B = D
  detects : X.BorelDetects y F
  dense : Dense (X.borelPoints y F)
  locus_embedding : Function.Injective (X.orbitAt y)
  algebra_embedding : Function.Injective (X.pullOrbit y f)
  stabilizer_reduction : (X.schemeStabilizer y).ideal.radical = Hull.ideal (X.stabilizer y)
  invariants : ∀ a, a ∈ G.rightInvariants (X.stabilizer y) ↔
    (Hull.incl (X.stabilizer y)).RightFixed a
  coordinate_squares : squareSet (X.orbitAt y).range ⊆ (X.pullOrbit y f).range
  image : ↑(X.pullOrbit y f).range = squareSet (G.rightInvariants (X.stabilizer y))
  restriction : (X.pullOrbit y f).range ≤ (X.orbitAt y).range
  invariant : (X.orbitAt y).range ≤ G.rightInvariants (X.stabilizer y)

variable {f : C →ₐ[K] X.firstInvariants}

theorem OrbitBounds.dimension {D : ℕ} (h : X.OrbitBounds y f)
    (sq : ∀ b : B, ∃ x, (f x).val = b^2) (hd : ringKrullDim C = D) :
    ringKrullDim B = D := by
  let φ := X.firstInvariants.val.comp f
  have hin : Function.Injective φ := fun _ _ he => h.injective (Subtype.ext he)
  have hk : RingHom.ker φ.toRingHom ≤ nilradical C := by
    rw [(RingHom.injective_iff_ker_eq_bot φ.toRingHom).mp hin]
    exact bot_le
  exact (Local.Squares.dim (f := φ.toRingHom) sq hk).symm.trans hd

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem OrbitBounds.row {D : ℕ} (h : X.OrbitBounds y f)
    (red : G.Reductive) (hb : X.BorelDetects y F)
    (sq : ∀ b : B, ∃ x, (f x).val = b^2) (hd : ringKrullDim C = D) :
    X.OrbitRow y f F D := by
  let := red.domain
  let := Function.Injective.isDomain (X.orbitAt y) hb.injective
  refine ⟨inferInstance,inferInstance,h.dimension sq hd,hb,hb.dense,hb.injective,h.detect,
    X.stabilizer_radical y,X.mem_orbit_invariants y (G.separating_of_smooth red.smooth),?_,?_,?_,?_⟩
  · rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
    obtain ⟨x,hx⟩ := sq b
    exact ⟨x,(congrArg (X.orbitAt y) hx).trans (map_pow _ _ _)⟩
  · apply Set.ext
    intro a
    constructor
    · rintro ⟨x,rfl⟩
      exact X.orbitAt_root y red.smooth (f x).property
    rintro ⟨r,hr,rfl⟩
    exact h.lower _ hr
  · rintro _ ⟨x,rfl⟩
    exact ⟨(f x).val,rfl⟩
  · rintro _ ⟨b,rfl⟩
    exact X.orbitAt_invariant y b

end AlgebraAction
end
end CharTwo.AffineGroup
