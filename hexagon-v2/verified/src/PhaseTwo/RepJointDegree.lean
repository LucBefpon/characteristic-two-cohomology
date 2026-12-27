import PhaseTwo.RepJoint

/-!
# Birationality of the joint projections

The full image bound for an orbit gives enough squares to identify
the first invariants in the joint algebra. The tower formula then
compares the projection degree with the ranks of the two orbit maps.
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

theorem orbit_separates (s : G.Smooth) (hi : Function.Injective (X.orbitAt x)) :
    ∀ a, (∀ g : G.Point K, g.eval (X.orbitAt x a) = 0) → a = 0 := by
  intro a ha
  apply hi
  rw [map_zero]
  exact G.separating_of_smooth s fun g => (ha g).trans (map_zero g.eval).symm

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem leg_injective {J : Subalgebra K A}
    (hX : Chain X x) {i : B →ₐ[K] J} (hi : ∀ b, (i b).val = X.orbitAt x b) :
    Function.Injective i := by
  intro a b hab
  apply hX.injective
  rw [← hi,← hi,hab]

theorem leg_first_image (red : G.Reductive) (hX : Chain X x)
    {J : Subalgebra K A} {Z : G.AlgebraAction J} {z : J →ₐ[K] K}
    (hZ : Z.orbitAt z = J.val) (hJ : J ≤ G.rightInvariants (X.stabilizer x))
    {i : B →ₐ[K] J} (hi : ∀ b, (i b).val = X.orbitAt x b) (he : X.Equivariant Z i) :
    ∀ a, a ∈ Set.range (i.toRingHom.comp X.firstInvariants.val.toRingHom) ↔
      a ∈ Z.lieInvariants := by
  let := red.domain
  intro a
  rw [← Z.first_eq_lie]
  constructor
  · rintro ⟨b,rfl⟩
    exact he.on_first b.property
  intro ha
  have hh := Z.orbitAt_square z red.smooth ha
  rw [hZ] at hh
  obtain ⟨u,hu⟩ := (mem_squares_iff (K := K) _).mp hh
  have hu' : u ∈ G.rightInvariants (X.stabilizer x) := by
    let := G.coordinate_char
    intro g hg
    apply frobenius_inj A 2
    change G.rightPull g u ^ 2 = u ^ 2
    rw [← map_pow,hu]
    exact hJ a.property g hg
  have hs := hX.equality
  rw [← X.first_eq_lie] at hs
  have hm : u ^ 2 ∈ ((X.orbitAt x).comp X.firstInvariants.val).range := by
    exact Set.ext_iff.mp hs _ |>.mpr ⟨u,hu',rfl⟩
  obtain ⟨b,hb⟩ := hm
  exact ⟨b,Subtype.ext ((hi b).trans (hb.trans hu))⟩

theorem leg_degree (red : G.Reductive) [IsDomain A] [IsDomain B] (hX : Chain X x)
    {J : Subalgebra K A} {Z : G.AlgebraAction J} {z : J →ₐ[K] K}
    (hZ : Z.orbitAt z = J.val) (hJ : J ≤ G.rightInvariants (X.stabilizer x))
    {i : B →ₐ[K] J} (hi : ∀ b, (i b).val = X.orbitAt x b) (he : X.Equivariant Z i)
    (hk : (Z.orbitDifferential z).ker = (X.orbitDifferential x).ker) :
    Degree.degree i.toRingHom (leg_injective hX hi) = 1 := by
  let := G.finite_lie
  have hin : Function.Injective (Z.orbitAt z) := by rw [hZ]; exact Subtype.val_injective
  have hd := X.dense_first_degree x (orbit_separates red.smooth hX.injective)
  have hd' := Z.dense_degree z (i.toRingHom.comp X.firstInvariants.val.toRingHom)
    ((leg_injective hX hi).comp Subtype.val_injective)
    (leg_first_image red hX hZ hJ hi he) (orbit_separates red.smooth hin)
  rw [OrbitRank.sameRank hk] at hd'
  apply Nat.eq_of_mul_eq_mul_left (show 0 <
    Degree.degree X.firstInvariants.val.toRingHom Subtype.val_injective by
      rw [hd]
      exact Nat.pow_pos (by decide))
  rw [mul_one]
  exact (Degree.degree_comp X.firstInvariants.val.toRingHom Subtype.val_injective
    i.toRingHom (leg_injective hX hi)).trans (hd'.trans hd.symm)


end PhaseTwo.Rep
