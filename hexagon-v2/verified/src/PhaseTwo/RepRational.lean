import PhaseTwo.RepRegularOrbit

/-!
# Constructing dominant rational maps between paired orbits

Equality of infinitesimal stabilizers gives both regularity on the
orbits and a scheme-theoretic dominant equivariant rational map on
the reduced closures. The first assertion also implies the necessary
inclusion of infinitesimal stabilizers.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}

theorem rational_of_kernel (red : G.Reductive) [Algebra.FiniteType K B]
    (hX : Chain X x) (hY : Chain Y y)
    (hs : X.stabilizer x = Y.stabilizer y)
    (hk : (X.orbitDifferential x).ker = (Y.orbitDifferential y).ker) :
    DominantEquivariantRationalMap X Y ∧ orbit_regular X x Y y := by
  let := red.domain
  let := Function.Injective.isDomain _ hX.injective
  let := Function.Injective.isDomain _ hY.injective
  let J := joint X x Y y
  let i := jointLeft X x Y y
  let j := jointRight X x Y y
  obtain ⟨Z,hZ,hi,hj⟩ := joint_projections red.smooth X x Y y
  have hJ : J ≤ G.rightInvariants (Y.stabilizer y) := by
    rw [← hs]
    exact joint_fixed X x Y y hs
  have hk' : (Z.orbitDifferential (G.ε.comp J.val)).ker = (Y.orbitDifferential y).ker :=
    (joint_kernel hZ hk.le).trans hk
  have hi' : ∀ b, (i b).val = X.orbitAt x b := fun _ => rfl
  have hj' : ∀ c, (j c).val = Y.orbitAt y c := fun _ => rfl
  have hdeg := leg_degree red hY hZ hJ hj' hj hk'
  refine ⟨dominant_of_degree_one i (leg_injective hX hi') hi j (leg_injective hY hj') hj
    joint_generated hdeg,?_⟩
  apply orbit_regular_of_fractions red
  intro b
  obtain ⟨c,d,hd,he⟩ := (Degree.degree_one_iff j.toRingHom (leg_injective hY hj')).mp hdeg (i b)
  exact ⟨c,d,(map_ne_zero_iff _ hY.injective).mpr hd,congrArg Subtype.val he⟩

theorem model_differential (s : G.Smooth) {π : B →ₐ[K] C} (m : Model X x Y y π) :
    (Y.orbitDifferential y).ker = (X.orbitDifferential x).ker := by
  ext v
  have he (b : B) : Y.orbitDifferential y v (π b) = X.orbitDifferential x v b := by
    rw [Y.orbitDifferential_inverse,X.orbitDifferential_inverse,
      compare_pull (G.separating_of_smooth s) m.equiv m.base]
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    apply LinearMap.ext
    intro b
    rw [← he,h]
    rfl
  intro h
  apply LinearMap.ext
  intro c
  obtain ⟨b,rfl⟩ := m.onto c
  rw [he,h]
  rfl

theorem paired_ker_iff (red : G.Reductive) (x : Null G) :
    FixesKernelAt red x ↔
      ((closureAction red.smooth x.property).orbitDifferential (atRep x.property)).ker =
      ((groupAction red x).orbitDifferential (groupPoint red x)).ker := by
  rw [model_differential red.smooth (cone_model red.smooth x.property),
    model_differential red.smooth (group_model red x),coneDifferential_ker,
    atE,involutionDifferential_ker,fixes_kernel_iff_eq]
  rfl

def OrbitRational (red : G.Reductive) (x : Null G) : Prop :=
  DominantEquivariantRationalMap (groupAction red x) (closureAction red.smooth x.property) ∨
  DominantEquivariantRationalMap (closureAction red.smooth x.property) (groupAction red x)

def OrbitIso (red : G.Reductive) (x : Null G) : Prop :=
  orbit_regular (groupAction red x) (groupPoint red x)
    (closureAction red.smooth x.property) (atRep x.property) ∧
  orbit_regular (closureAction red.smooth x.property) (atRep x.property)
    (groupAction red x) (groupPoint red x)

theorem paired_rational (red : G.Reductive) (x : Null G) (h : FixesKernelAt red x) :
    DominantEquivariantRationalMap (groupAction red x) (closureAction red.smooth x.property) ∧
    DominantEquivariantRationalMap (closureAction red.smooth x.property) (groupAction red x) ∧
    OrbitIso red x := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨_,_,hX,hY⟩ := restriction_and_images red x
  have hk := (paired_ker_iff red x).mp h
  obtain ⟨f,hf⟩ := rational_of_kernel red hY hX (stabilizer_close red x) hk.symm
  obtain ⟨g,hg⟩ := rational_of_kernel red hX hY (stabilizer_close red x).symm hk
  exact ⟨f,g,hf,hg⟩

theorem orbit_iso_iff (red : G.Reductive) (x : Null G) : OrbitIso red x ↔ FixesKernelAt red x := by
  refine ⟨fun h => ?_,fun h => (paired_rational red x h).2.2⟩
  exact (paired_ker_iff red x).mpr
    (le_antisymm (orbit_regular_kernel h.1) (orbit_regular_kernel h.2))


end PhaseTwo.Rep
