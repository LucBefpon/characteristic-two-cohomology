import RealizationOpposite
import PhaseTwo.ManuscriptSteinbergConjugate
import CharTwo.LocalTorusNormal
import CharTwo.LocalGeometricGroup

/-! # A torus test for closed normal subgroups of a matched group

Any nonzero tangent weight in a normal subgroup forces both root
parameters and the entire coroot. The remaining toral tangents have
trivial intersection with the contracted radical. Conjugacy into the
positive half then detects the subgroup on torus points.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
  [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]
  {J : Subgroup (H.Point L)} (g : Geometry E)
  (hn : J.Normal) (hc : H.Closed (J : Set (H.Point L)))
  (ht : ∀ t, D.T.τ t ∈ J → t = 1)
open PhaseTwo.ManuscriptPicard.Unipotent.CrossSection Polynomial

include g hn hc ht

theorem no_positive {a : D.P} (ha : a ∈ E.roots) {v : H.lie} (hw : D.T.Weight a v)
    (hv : v ∈ subgroupLie J) (hne : v ≠ 0) : False := by
  obtain ⟨P⟩ := g.pins
  let p := P a ha
  have ha0 := ((E.positive _).mp ha).1
  have hp : ∀ t, p.plus.u t ∈ J := by
    apply parameterInside g.separating _ hc
    obtain ⟨c,he⟩ := g.rootLine ha0 (parameterWeight p.plus) hw hne
    exact he.symm ▸ (subgroupLie J).smul_mem c hv
  have hv' := p.implements.adjoint hw
  rw [E.reflection_neg _ ha] at hv'
  have hm : ∀ t, p.minus.u t ∈ J := by
    apply parameterInside g.separating _ hc
    obtain ⟨c,he⟩ := g.rootLine (neg_ne_zero.mpr ha0) (parameterWeight p.minus) hv'
      ((localAdEquiv p.n).map_ne_zero_iff.mpr hne)
    exact he.symm ▸ (subgroupLie J).smul_mem c (Hull.normal_ad hn hv p.n)
  have hJ : p.n ∈ J := by rw [p.word];exact J.mul_mem (J.mul_mem (hp _) (hm _)) (hp _)
  have hzero : Lattice.pair a (E.coroot a) = 0 := by
    apply powers_separate (K := L)
    intro z
    have h := hm (z : L)
    rw [p.gauss] at h
    have h' := (J.mul_mem_cancel_left (J.mul_mem (hp _) hJ)).mp
      ((J.mul_mem_cancel_right (hp _)).mp h)
    rw [← character_pair,ht _ h',character_one]
  have := (E.reflection a ha).1
  omega

theorem lie_toral : subgroupLie J ≤ subgroupLie D.T.τ.range := by
  intro v hv
  let := finiteLie H
  have reg : RegularCoefficients H.localAction := by
    intro f w
    obtain ⟨b,rfl⟩ := jetSurjective H f
    exact ⟨ad_function w b,ad_function_eval w b⟩
  let s := D.T.split_regular reg
  rw [← s.sum_proj v]
  apply Submodule.sum_mem
  intro a _
  have hm := s.proj_mem (S := subgroupLie J)
    (fun _ _ _ hy => Hull.normal_ad hn hy _) hv a
  have hw : D.T.Weight a (s.proj a v) := D.T.test_eig_iff.mp (s.weight_proj _ v)
  by_cases ha : a = 0
  · subst a
    exact g.central _ hw
  by_cases hz : s.proj a v = 0
  · rw [hz];exact Submodule.zero_mem _
  exfalso
  rcases g.support a ha _ hz hw with h|h
  · exact no_positive g hn hc ht h hw hm hz
  obtain ⟨P⟩ := g.pins
  let p := P (-a) h
  have hw' := p.implements.adjoint hw
  have he : E.rootReflection (-a) a = -a := by
    simpa only [neg_neg,map_neg] using congrArg Neg.neg (E.reflection_neg _ h)
  rw [he] at hw'
  exact no_positive g hn hc ht h hw' (Hull.normal_ad hn hm p.n)
    ((localAdEquiv p.n).map_ne_zero_iff.mpr hz)

theorem normal_detected : J = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  obtain ⟨y,hy⟩ := Flags.conjugate_half H.separating_of_reduced.geometric g x
  have hj : y⁻¹*x*y ∈ J := by simpa only [inv_inv] using hn.conj_mem x hx y⁻¹
  obtain ⟨_,⟨t,rfl⟩,he⟩ := D.T.half_limit hy
  have hT : D.T.τ t ∈ J := by
    apply hc.test
    intro b hb
    obtain ⟨p,hp,ep⟩ := he b
    have eq : p = 0 := by
      apply poly_units_ext
      intro z
      rw [ep,D.T.flow_eq,hb _ (hn.conj_mem _ hj _),eval_zero]
    rw [← hp,eq,eval_zero]
  rw [ht _ hT,map_one] at he
  let S := J ⊓ D.T.rising E.twiceRho
  have hs : y⁻¹*x*y ∈ S := by
    refine ⟨hj,fun b => ?_⟩
    obtain ⟨p,hp,ep⟩ := he b
    rw [Point.one_eval,Algebra.algebraMap_self_apply] at hp
    exact ⟨p,hp,ep⟩
  have hconn : H.Connected (S : Set (H.Point L)) := by
    apply D.T.contracted_connected S.one_mem _ (show S ≤ D.T.rising E.twiceRho from inf_le_right)
    intro t h z hz
    exact ⟨hn.conj_mem z hz.1 t,D.T.rising_normal _ t h z hz.2⟩
  have heq : y⁻¹*x*y = 1 := by
    apply Flags.trivial hconn _ hs
    intro v hv
    apply Flags.tangent_intersection (T := D.T) (η := -E.twiceRho)
    · exact Hull.lie_le (D.T.torus_half _) (lie_toral g hn hc ht
        (Hull.lie_le (show S ≤ J from inf_le_left) hv))
    rw [neg_neg]
    exact Hull.lie_le (show S ≤ D.T.rising E.twiceRho from inf_le_right) hv
  exact mul_left_cancel (a := y⁻¹) (mul_right_cancel (b := y) (by
    rw [heq,mul_one,inv_mul_cancel]))

#print axioms lie_toral
#print axioms normal_detected
end PhaseTwo.Manuscript.Forms.Comparison
