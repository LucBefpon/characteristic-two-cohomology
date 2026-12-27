import PhaseTwo.ManuscriptLateSpOrbitGram
import PhaseTwo.ManuscriptLateSpOrbitPull

/-! # Proposition 12.1, the ordinary rank scheme as an orbit closure -/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Minors (gram RankRing frameMap witness Family)
open Pf (select Rect ordinary)
variable {r : ℕ}
open PhaseTwo.Orbit PhaseTwo.Multiplicity
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
attribute [local instance] finite
variable [CharP K 2] [IsAlgClosed K]

theorem generic_zero {b : MatPoly (Letter n) K} {x : Null (group K n)}
    (hx : Realizes x (origin n r K)) (h : orbitPull x b = 0) :
    evalMatrix (witness K n r) b = 0 := by
  let A := Family n K
  let L := AlgebraicClosure (FractionRing A)
  let f := (algebraMap (FractionRing A) L).comp (algebraMap A (FractionRing A))
  have hf : Function.Injective f :=
    (algebraMap (FractionRing A) L).injective.comp (IsFractionRing.injective A (FractionRing A))
  let : Algebra K L := (f.comp (algebraMap K A)).toAlgebra
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let φ : Family n K →ₐ[K] L := { f with commutes' := fun _ => rfl }
  obtain ⟨g,hg⟩ := generic_origin r φ.toRingHom hf
  obtain ⟨a,rfl⟩ := (points K n L).surjective g
  apply hf
  change φ (evalMatrix _ b) = φ 0
  rw [map_zero,← AlgHom.comp_apply,evalMatrix_comp]
  have he := orbitPull_test hx a
  rw [origin_map] at he
  exact (DFunLike.congr_fun (congrArg (evalMatrix (K := K)) hg) b).trans
    ((DFunLike.congr_fun he.symm b).trans (by rw [AlgHom.comp_apply,h,map_zero]))

theorem orbit_kernel {x : Null (group K n)} (hx : Realizes x (origin n r K)) :
    RingHom.ker (orbitMap x) = Minors.rankIdeal K n r := by
  apply le_antisymm
  · intro b hb
    have he := generic_zero hx ((orbit_zero x b).mp hb)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply Minors.frame_injective K n r
    rw [map_zero]
    exact he
  intro b hb
  apply (orbit_zero x b).mpr
  apply (group K n).separating_of_smooth (reductive K n).smooth
  intro g
  have he := orbitPull_test hx g
  rw [origin_map] at he
  rw [map_zero,← AlgHom.comp_apply,he]
  have h := origin_rank (points K n K g) r
  exact ((Minors.rank_test _).mpr (by rw [Symplectic.value,variableMatrix_eval]; exact h)) hb

theorem orbit_iso (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n r : ℕ) :
    ∃ x : Null (group K n), Realizes x (origin n r K) ∧
      Nonempty (RankRing K n r ≃ₐ[K] GroupCoord (reductive K n) x) := by
  obtain ⟨x,hx⟩ := realizes_matrix (Minors.gram_transpose _ _) (origin_square n r K)
  let e : RankRing K n r →ₐ[K] GroupCoord (reductive K n) x :=
    Ideal.Quotient.liftₐ _ (orbitMap x) (fun _ h => (orbit_kernel hx).ge h)
  refine ⟨x,hx,⟨AlgEquiv.ofBijective e ⟨?_,?_⟩⟩⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Minors.rankIdeal K n r) z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((orbit_kernel hx).le hz)
  intro a
  obtain ⟨b,hb⟩ := orbitMap_onto x a
  exact ⟨Minors.proj K n r b,hb⟩

end
end PhaseTwo.ManuscriptLate.Sp
