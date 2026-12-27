import PhaseTwo.ManuscriptEarlySpecialMiddleAction

/-! # The middle lift is a minuscule highest vector -/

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

theorem first_minuscule (r : ℕ) : IsMinuscule (data K n) (first n r) := by
  intro x hx
  obtain ⟨i,j,h,rfl⟩ := (root_iff K _).mp hx
  rw [coroot_eq K h,pair_first]
  change i.val < j.val at h
  split_ifs <;> omega

theorem middle_nonzero : middleLift K h ≠ 0 := by
  intro he
  have hh := read_middle K h
  rw [he,map_zero] at hh
  have hr := congrArg (coneEval (rep K h.le).val (rep K h.le).property) hh
  rw [map_zero,minorN_eval,rep_matrix,corner_stair K le_rfl] at hr
  exact zero_ne_one hr

theorem middle_highest :
    middleLift K h ∈ Highest (data K n) (onCup K n).rep (first n s) := by
  have hc := coefficient_eq K (by omega : s ≤ n+1)
  rw [show n+1-s = s by omega] at hc
  apply (PhaseTwo.Manuscript.Hull.highest_iff (reductive K n)).mpr
  constructor
  · rintro _ ⟨t,rfl⟩
    change (onCup K n).rep.onPoints ((flag K n).T.τ t) _ =
      (flag K n).T.χ _ ((flag K n).T.τ t) • _
    rw [act_rep,Torus.χ_apply]
    apply middle_left
    rw [hc,(group K n).commutesLR,
      CharTwo.Highest.principalMinor_left_torus (reductive K n) (flag K n) (data K n),map_smul]
  intro u hu
  rw [act_rep]
  refine (middle_left K h u 1 ?_).trans (one_smul _ _)
  rw [hc,(group K n).commutesLR,
    (CharTwo.Highest.principalMinor_spec (reductive K n) (flag K n) (data K n)
      (first n s) (first_dominant K s)).upper u hu,one_smul]

theorem reflects_by_permutation (w : Module.End ℤ (Lattice n)) (hw : w ∈ (data K n).reflections) :
    ∃ σ : Equiv.Perm (I n), (flag K n).Implements (permPt K σ) w := by
  obtain ⟨v,hv,_⟩ := reflections_equiv (data K n) hw
  obtain ⟨g,hg⟩ := (data K n).reflections_normalize hw
  obtain ⟨σ,hp,_⟩ := normalizer_permutation K (w := v) (g := g) (hv.symm ▸ hg)
  refine ⟨σ⁻¹,fun t => ?_⟩
  obtain ⟨u,_,hu⟩ := hg t
  refine ⟨u,?_,hu⟩
  apply (points K n K).injective
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change points K n K ((permPt K σ⁻¹)⁻¹ * (torus K n).τ t * _) i j =
    points K n K ((torus K n).τ u) i j
  have hh : character (v (letter i)) t = character (letter i) u := by
    change character (v.toLinearMap _) _ = _
    rw [hv,hu]
  rw [hp,character_letter,character_letter] at hh
  rw [permPt_conj_diag,inv_inv,torus_matrix,diagonal_apply,diagonal_apply,hh]
  simp only [σ.injective.eq_iff]

end
end PhaseTwo.Manuscript.Special
