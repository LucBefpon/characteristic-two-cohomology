import PhaseTwo.ManuscriptEarlySpecialScalarFull

/-! # The projection is an isomorphism on both normalizations below half rank -/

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

open CharTwo.OrbitOpen

omit [CharP K 2] [IsAlgClosed K] in
private theorem iso_of_unique {L B : Type} [CommRing L] [Algebra K L]
    [CommRing B] [Algebra K B] {i : B →ₐ[K] L} (hi : Fppf i.toRingHom)
    (h : ∀ {D : Type} [CommRing D] [Algebra K D] (f g : L →ₐ[K] D),
      g.comp i = f.comp i → g = f) : Function.Bijective i := by
  obtain ⟨p,hp,_⟩ := hi.descend (AlgHom.id K L) (fun u v hv => h v u hv)
  exact ⟨hi.injective,fun b => ⟨p b,DFunLike.congr_fun hp b⟩⟩

include q red in
theorem group_projection (hs : 2*rk y < n+1) :
    Function.Bijective
      (Translation.inclusion red (reductive K n) π (lieImage π y) y (q.relates red y)) := by
  obtain ⟨a⟩ := label K y
  let m := q.groupMark red a
  have ht := Translation.normalized_torsor red (reductive K n) q.isogeny m.data m.label m.square
    m.isOpen m.conjugate m.related
  apply iso_of_unique ht.fppf
  intro D _ _ f g e
  obtain ⟨t,⟨htg,he⟩,_⟩ := ht.transit f g e
  rw [q.minus a hs,Subgroup.mem_bot] at htg
  subst t
  exact (ht.translate f 1 (Subgroup.one_mem _)).unique ⟨he,e⟩ ⟨(one_mul _).symm,rfl⟩

include q red in
theorem lie_projection (hs : 2*rk y < n+1) :
    Function.Bijective (LieTranslation.inclusion red (reductive K n)
      (π := π) (y := y) (x := lieImage π y) rfl) := by
  obtain ⟨a⟩ := label K y
  have ht := (q.lieMark red a).normalized_torsor
  apply iso_of_unique ht.fppf
  intro D _ _ f g e
  obtain ⟨t,⟨htg,he⟩,_⟩ := ht.transit f g e
  rw [q.minus_lie a hs,LieTranslation.first_equations] at htg
  have ht0 : t = 0 := by
    apply LinearMap.ext
    intro b
    exact htg.1 b (by simp)
  rw [ht0,add_zero] at he
  exact ht.generated.ext e he

end ScalarQuotient

end
end PhaseTwo.Manuscript.Special
