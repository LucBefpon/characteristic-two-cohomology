import PhaseTwo.ManuscriptEarlySpecialOpenIso
import PhaseTwo.CAlgebra

/-! # Open orbits under a central isogeny -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

open CharTwo.OrbitOpen
namespace QuotientOrbit
variable {P Q X Y : Target K}

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]

def project (π : (group K n).Hom G) :
    Morphism (groupFunctor (group K n)) (groupFunctor G) where
  app g := π.point g
  nat _ _ := rfl

omit [CharP K 2] [IsAlgClosed K] [NeZero n] in
theorem project_cover (hπ : CentralIsogeny π) : Covered (project π) := by
  intro D _ _ w
  obtain ⟨T,_,_,u,v,hu,hv⟩ := fppf_square (isogeny_fppf hπ) w.eval
  refine ⟨T,_,_,u,⟨v⟩,hu,Point.ext hv.square,?_⟩
  intro W _ _ l z he
  obtain ⟨f,⟨hl,hz⟩,hf⟩ := hv.lift l z.eval (congrArg Point.eval he)
  exact ⟨f,⟨hl,Point.ext hz⟩,fun g hg => hf g ⟨hg.1,congrArg Point.eval hg.2⟩⟩

/-- Inverse morphisms on the represented opens, commuting with the
prescribed group projection on the fppf quotient charts. -/
def Projected (π : (group K n).Hom G)
    (U : (group K n).AlgebraAction B) (u : B →ₐ[K] K)
    (V : G.AlgebraAction C) (v : C →ₐ[K] K) : Prop :=
  ∃ (f : Morphism (orbit U u) (orbit V v)) (g : Morphism (orbit V v) (orbit U u)),
    (∀ (D : Type) [CommRing D] [Algebra K D] (z : (orbit U u).obj D), g.app (f.app z) = z) ∧
    (∀ (D : Type) [CommRing D] [Algebra K D] (z : (orbit V v).obj D), f.app (g.app z) = z) ∧
    ∀ (D : Type) [CommRing D] [Algebra K D] (h : (group K n).Point D)
      (z : (orbit U u).obj D), z.val = h.eval.comp (U.orbitAt u) →
        (f.app z).val = (π.point h).eval.comp (V.orbitAt v)

variable [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {U : (group K n).AlgebraAction B} {u : B →ₐ[K] K}
    {V : G.AlgebraAction C} {v : C →ₐ[K] K}

theorem projected (red : G.Reductive) (hπ : CentralIsogeny π)
    (hu : Function.Injective (U.orbitAt u)) (hv : Function.Injective (V.orbitAt v))
    (hs : ∀ (D : Type) [CommRing D] [Algebra K D] (g : (group K n).Point D),
      π.point g ∈ (V.schemeStabilizer v).points D ↔ g ∈ (U.schemeStabilizer u).points D) :
    Projected π U u V v := by
  have hm := OrbitOpen.quotient U u (reductive K n) hu
  have ht := OrbitOpen.quotient V v red hv
  obtain ⟨f,g,he,hg,hf⟩ := comparison hm.cover (project_cover hπ) ht.cover (by
    intro D _ _ g h
    rw [hm.fibers,ht.fibers,← hs]
    change _ ↔ (π.point g)⁻¹ * π.point h ∈ _
    rw [map_mul,map_inv])
  refine ⟨f,g,hg,hf,?_⟩
  intro D _ _ a z hz
  have h : z = (OrbitOpen.projection U u (orbit_cover U u (reductive K n) hu)).app a :=
    Subtype.ext hz
  rw [h]
  exact congrArg Subtype.val (congrArg
    (fun q : Morphism (groupFunctor (group K n)) (orbit V v) => q.app a) he)

end QuotientOrbit

end
end PhaseTwo.Manuscript.Special
