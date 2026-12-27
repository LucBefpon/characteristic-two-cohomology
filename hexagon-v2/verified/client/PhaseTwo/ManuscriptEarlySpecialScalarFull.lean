import PhaseTwo.ManuscriptEarlySpecialScalarSmooth
import PhaseTwo.ManuscriptNormalDerived
import PhaseTwo.ManuscriptLateClassicalA

/-! # Normality of both full loci for the scalar quotient -/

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

namespace ScalarQuotient
variable (q : ScalarQuotient π p) (red : G.Reductive) (a : Label K y)

open CharTwo.DegreeTable PhaseTwo.ManuscriptLate.Classical

theorem target_type
    (b : (q.isogeny.pushFlag (reductive K n) red (flag K n)).Data) :
    Nonempty (HasType b (typeA n)) := by
  let r := reductive K n
  have hi := q.isogeny.characterPull_injective r red (flag K n)
  obtain ⟨g,hg⟩ := cartan_transport (d := b) (e := data K n)
    (q.isogeny.characterPull r red (flag K n)) (q.isogeny.roots_image_eq r red (data K n) b)
    (fun _ _ _ _ h => hi h) (fun _ _ _ _ _ _ h => hi (by rw [map_add,h]))
    (fun c _ hb => q.isogeny.pair_push r red (data K n) b hb
      (q.isogeny.root_pull r red (data K n) b hb) c)
  let a := type K n
  refine ⟨a.simpleEquiv.trans g.symm,fun i j => ?_⟩
  change cartan b (g.symm (a.simpleEquiv i)) (g.symm (a.simpleEquiv j)) = _
  rw [hg,g.apply_symm_apply,g.apply_symm_apply]
  exact a.cartan i j

include q red in
theorem full : IsIntegrallyClosed G.Involutions ∧ IsIntegrallyClosed G.Cone := by
  obtain ⟨b⟩ := (q.isogeny.pushFlag (reductive K n) red (flag K n)).data_exists red
  obtain ⟨ht⟩ := q.target_type red b
  exact ⟨ManuscriptNormal.involutions red,(of_type red (of_A red ht)).1⟩

end ScalarQuotient

end
end PhaseTwo.Manuscript.Special
