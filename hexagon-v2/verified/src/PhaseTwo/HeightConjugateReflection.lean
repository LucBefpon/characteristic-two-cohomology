import PhaseTwo.HeightConjugateScalar

/-! # The integral coroot reflection survives extension on all test tori -/

noncomputable section
namespace PhaseTwo.HeightConjugate
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {T : G.Torus r} {F : G.Flag} {d : F.Data}
    {L : Type} [Field L] [Algebra K L]

open SplitMap

variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

def reflect (a y : Lattice r) (t : Fin r → Rˣ) : Fin r → Rˣ :=
  fun j => t j * (((∏ i, t i ^ a i) ^ y j)⁻¹)

theorem reflect_map (a y : Lattice r) (f : Rˣ →* Sˣ) (t : Fin r → Rˣ) :
    (fun i => f (reflect a y t i)) = reflect a y (fun i => f (t i)) := by
  funext j
  simp only [reflect,map_mul,map_inv,map_zpow,map_prod]

theorem specialize (f : G.SplitMap r) (t : Fin r → Rˣ) :
    Point.extend (eval K t) (f.hom _ (universal K r)) = f.hom R t := by
  rw [f.natural]
  exact congrArg (f.hom R) (tuple_eval t)

theorem specialize_reflection (f : G.SplitMap r) (a y : Lattice r) (t : Fin r → Rˣ) :
    Point.extend (eval K t) (f.hom _ (reflect a y (universal K r))) =
      f.hom R (reflect a y t) := by
  rw [f.natural,reflect_map]
  exact congrArg (fun z => f.hom R (reflect a y z)) (tuple_eval t)

theorem specialize_conjugate (f : G.SplitMap r) (n : G.Point K) (t : Fin r → Rˣ) :
    Point.extend (eval K t) ((conjugate n).point (f.hom _ (universal K r))) =
      (conjugate n).point (f.hom R t) := by
  rw [conjugate_point,map_mul,map_mul,map_inv,extend_base,specialize,conjugate_point]

theorem reflection_test [Infinite K] {a y : F.P} (h : F.Coroot a y) :
    ∃ n : G.Point K, ∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin F.rank → Sˣ),
      (conjugate n).point (F.T.splitMap.hom S t) =
        F.T.splitMap.hom S (reflect a y t) := by
  obtain ⟨_,n,hn⟩ := h
  let z := universal K F.rank
  have he : (conjugate n).point (F.T.splitMap.hom _ z) =
      F.T.splitMap.hom _ (reflect a y z) := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    apply laurent_ext
    intro t
    rw [← Point.extend_eval,← Point.extend_eval]
    dsimp only [z]
    rw [specialize_conjugate,specialize_reflection,F.T.splitMap_ground,conjugate_at,hn]
    rfl
  refine ⟨n,fun S _ _ t => ?_⟩
  rw [← specialize_conjugate,← specialize_reflection]
  exact congrArg (Point.extend (eval K t)) he

theorem reflected_hom [Infinite K] {a y : F.P} (h : F.Coroot a y) :
    ∃ n : (G.extendField L).Point L, ∀ t : TorusPoints L F.rank,
      n⁻¹ * (scalar_torus L F.T).τ t * n =
        (scalar_torus L F.T).τ (t * (cocharacter y (character a t))⁻¹) := by
  obtain ⟨n,hn⟩ := reflection_test h
  refine ⟨extendPoint L n,fun t => ?_⟩
  apply (G.restrictPoint L L).injective
  rw [map_mul,map_mul,map_inv,extendPoint_eq,scalar_ground,scalar_ground,← conjugate_point]
  exact hn L t

end PhaseTwo.HeightConjugate
end
