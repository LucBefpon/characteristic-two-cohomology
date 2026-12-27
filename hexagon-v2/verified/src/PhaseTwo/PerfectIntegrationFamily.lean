import PhaseTwo.PerfectIntegrationPull

/-!
# The integration problem on perfect reduced algebras

The hypotheses only prescribe the derivative, group law and the values
at elements of each coefficient algebra. No prescribed geometric map
or equality on infinitesimal invariants is included.
-/
namespace PhaseTwo.PerfectIntegration
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
open LineRing
attribute [local instance] LineRing.polynomial_reduced
variable (red : G.Reductive)

abbrev Family (G : AffineGroup K A) :=
  ∀ (R : Type) [CommRing R] [Algebra K R] [IsReduced R] [PerfectRing R 2],
    (G.Cone →ₐ[K] R) → (G.Involutions →ₐ[K] R)

def Natural (f : Family G) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] [IsReduced R] [PerfectRing R 2]
    (S : Type) [CommRing S] [Algebra K S] [IsReduced S] [PerfectRing S 2]
    (u : R →ₐ[K] S) p, f S (u.comp p) = u.comp (f R p)

def Equivariant (f : Family G) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] [IsReduced R] [PerfectRing R 2]
    (p : G.Cone →ₐ[K] R) (g : G.Point R),
    f R ((G.coneAction red.smooth).point p g) =
      (G.involutionAction red.smooth).point (f R p) g

def Lines (f : Family G) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] [IsReduced R] [PerfectRing R 2]
    (p : G.Cone →ₐ[K] R), ∃ q : G.Involutions →ₐ[K] R[X],
    AdditiveLaw q ∧ Differential p q ∧
    ∀ t : R, (sample (AlgHom.id K R) t).comp q = f R (LineField.scalePoint p t)

def canonical : Family G := fun R _ _ _ _ => points red R

theorem natural : Natural (canonical red) := by
  intro R _ _ _ _ S _ _ _ _ v p
  exact SquarePair.natural red v p

theorem equivariant : Equivariant red (canonical red) := by
  intro R _ _ _ _ p g
  exact points_act red p g

theorem lines : Lines (canonical red) := by
  intro R _ _ _ _ p
  obtain ⟨q,hq,_⟩ := LineRing.perfect red p
  refine ⟨q,fun _ _ _ => value_add red hq,velocity red hq,fun t => ?_⟩
  apply Eq.symm
  apply (points_iff red _ _).mpr
  have h := hq.map (sample (AlgHom.id K R) t)
  rw [ray_sample,AlgHom.id_comp] at h
  exact h

def fields (f : Family G) : LineFamily.Family G :=
  fun L _ _ _ _ => f L

end
end PhaseTwo.PerfectIntegration
