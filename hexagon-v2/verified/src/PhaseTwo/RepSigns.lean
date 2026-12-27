import PhaseTwo.RepOpen

/-!
# Signs for the open representative

If a positive root stays positive, conjugation by its negative parameter
can only insert a negative unipotent factor. Minimality forces that
factor to be toral and hence trivial. Taking velocities shows that the
root is fixed. This directly treats all positive roots.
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

omit [Algebra.FiniteType K A] in
theorem moved_negative {p : d.RootGroups} (hs : p.RootSpaces)
    {a : F.P} (q : F.Parameter a) {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements n w.toLinearMap) (ha : -w a ∈ d.roots) (x : K) :
    n * q.u x * n⁻¹ ∈ F.minus := by
  have hp := hs.support.positive _ ha
  rw [height,neg_pair] at hp
  have hz := neg_ne_zero.mp ((d.positive _).mp ha).1
  have he := (q.moved_scaled _ hn).into F.minus hs.support hz (by
    intro j hj
    apply hs.negative_generated
    change Lattice.pair _ d.twiceRho < 0
    rw [smul_pair]
    exact mul_neg_of_pos_of_neg (by omega) (show Lattice.pair (w a) d.twiceRho < 0 by omega)) x
  rwa [q.moved_at] at he

omit [Algebra.FiniteType K A] in
theorem fixed_parameter_weight {a : F.P} (q : F.Parameter a) (hne : q.vector ≠ 0)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hc : ∀ t, n * q.u t * n⁻¹ = q.u t) : w a = a := by
  have he : q.moved n = q.path :=
    Point.polynomial_ext (fun t => by rw [q.moved_at,hc,q.path_at])
  have hv : localAd n q.vector = q.vector := by
    apply Subtype.ext
    apply Dual.ext
    intro b
    rw [localAd,Hom.tangent_apply,q.vector_apply,q.vector_apply]
    exact congrArg (fun z => ((Point.eval z) b).coeff 1) he
  have hw := hn.adjoint q.vector_weight
  rw [hv] at hw
  by_contra h
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) h
  exact ht (Units.ext (smul_left_injective K hne ((hw t).symm.trans (q.vector_weight t))))

theorem minimal_commutes (red : G.Reductive)
    {x : A} (hx : x ≠ 0) (hh : d.weights.Highest G.regularL d.rootSum x)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hi : n⁻¹ = n) (hl : MinimalHeight d n w x) {u : G.Point K}
    (hu : u ∈ F.Uminus) (hu' : n * u * n⁻¹ ∈ F.Uminus) :
    n * u * n⁻¹ = u := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hs := rank.spaces hd
  let b := n * u * n⁻¹ * u⁻¹
  have hb : b ∈ F.Uminus := hs.lower_mul _ hu' _ (unipotents_inv hu)
  have hc : IsConj n (n * b) := by
    refine isConj_iff.mpr ⟨u,?_⟩
    have hsq (a : G.Point K) : n * (n * a) = a := by
      conv_lhs => lhs; rw [← hi]
      exact inv_mul_cancel_left _ _
    simp only [b,mul_assoc,hsq,hi]
  have hn' : F.Implements n⁻¹ w.toLinearMap := by rw [hi]; exact hn
  have ht := opposite_minimal red hx hh hn hn' hb.1 (conjugate_inv hi hc) (hl _ hc)
  exact mul_inv_eq_one.mp (F.T.no_unipotent ht hb.2)

theorem minimal_signs (red : G.Reductive)
    {x : A} (hx : x ≠ 0) (hh : d.weights.Highest G.regularL d.rootSum x)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hi : n⁻¹ = n) (hl : MinimalHeight d n w x) :
    ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  have hs : p.RootSpaces := rank.spaces hd
  intro a ha
  rcases moved_root rank.support ha hn with h|h
  · let q := p.root a ha
    have hc (t : K) : n * q.minus.u t * n⁻¹ = q.minus.u t := by
      have hm := moved_negative hs q.minus hn (by rw [map_neg,neg_neg]; exact h) t
      have hu : n * q.minus.u t * n⁻¹ ∈ F.Uminus := by
        simpa only [inv_inv] using unipotents_conj (t := n⁻¹) (C := F.minus)
          (q.negative t) (by simpa only [inv_inv] using hm)
      exact minimal_commutes red hx hh hn hi hl (q.negative t) hu
    have he := fixed_parameter_weight q.minus (hs.minus_nonzero ha) hn hc
    rw [map_neg,neg_inj] at he
    exact Or.inl he
  exact Or.inr h

end PhaseTwo.Rep
