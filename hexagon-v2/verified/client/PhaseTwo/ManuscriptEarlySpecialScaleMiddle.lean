import PhaseTwo.ManuscriptEarlySpecialScaleSeparate

/-! # Center characters of the two sets of generators -/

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

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Spin
open PhaseTwo.Manuscript.Hull
variable {s : ℕ} (h : 2*s = n+1)

theorem scale_middle : ScalarWeight (onCup K n) s (middleLift K h) := by
  let T := torus K n
  let X := onCup K n
  have hw := (middle_highest K h).2
  have he : ∀ g : (group K n).Point K, ∀ hg : g ∈ T.τ.range,
      X.act g (middleLift K h) = (Hull.member T.τ.range hg).eval (T.characterCoord (first n s))
        • middleLift K h := by
    rintro _ ⟨t,rfl⟩
    rw [← act_rep]
    change X.rep.onPoints (T.τ t) _ = (T.chartPoint t).eval (T.characterCoord _) • _
    rw [T.chartPoint_eval]
    have hh := hw (T.τ t) ⟨t,rfl⟩
    change _ = T.χ (first n s) (T.τ t) • _ at hh
    rwa [T.χ_apply] at hh
  intro R _ _ p u hu
  have hv := (AlgebraAction.eigen_iff_points T.τ.range X T.closed _ _).mp he
    R p (T.pointOfUnits fun _ => u)
  change _ = ((torus K n).pointOfUnits fun _ => u).eval ((torus K n).characterCoord (first n s)) *
    _ at hv
  rw [scale_first K u hu (by omega : s ≤ n+1)] at hv
  exact hv

theorem scale_involution (a : loci K n) :
    ScalarWeight ((group K n).involutionAction (reductive K n).smooth) 0 a := by
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective (group K n).σ a
  intro R _ _ p u hu
  rw [pow_zero,one_mul]
  let H := group K n
  let g := scale K n u
  have he := DFunLike.congr_fun (H.involution_equivariant (reductive K n).smooth p g) a
  rw [AlgHom.comp_apply,conjugation_point] at he
  let v : H.Point R := ⟨p.comp (Inversion.restrict H.σ)⟩
  have hc : g⁻¹ * v * g = v := by rw [mul_assoc,← scale_central K u hu,inv_mul_cancel_left]
  exact he.trans (congrArg (fun y : H.Point R => y.eval a) hc)

theorem scale_sq (a : N K n) : ScalarWeight (onCup K n) 0 (sq K n a) := by
  obtain ⟨b,rfl⟩ := (translateIso K n).surjective a
  have hi : ((group K n).involutionAction (reductive K n).smooth).Equivariant (onCup K n)
      (fromI K n) := by
    apply AlgebraAction.equivariant_of_points ((group K n).separating_of_smooth (reductive K n).smooth)
    intro g x
    have he := fromI_equivariant K (n := n) g x
    rw [act_rep,act_rep] at he
    exact he.symm
  exact (scale_involution K b).push hi

end
end PhaseTwo.Manuscript.Special
