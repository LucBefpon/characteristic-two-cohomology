import PhaseTwo.ManuscriptEarlyRanks
import PhaseTwo.ManuscriptEarlyFixed
import PhaseTwo.ManuscriptEarlyLongSolution

/-! # The cascade and its residual Lie algebra in Lemma 5.2 -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

structure Frame (G : AffineGroup K A) (M : AffineGroup K B) where
  red : G.Reductive
  F : G.Flag
  d : F.Data
  p : d.RootGroups
  spaces : p.RootSpaces
  rank : d.RootRank
  nd : d.NoDouble
  w : F.P ≃ₗ[ℤ] F.P
  hw : WeylInvolution d w
  C : Finset F.P
  hc : InvolutionCascade d w C
  n : G.Point K
  hn : F.Implements n w.toLinearMap
  hi : n^2 = 1
  s : ℕ
  π : F.P →ₗ[ℤ] Lattice s
  hs : Function.Surjective π
  anti : Anti F w n hs
  redM : M.Reductive
  ι : M.Hom G
  embed : FixedEmbedding F n hs ι

variable (r : Frame G M)

abbrev Frame.I := ↥r.C
abbrev Frame.axes := toralAxes r.F
abbrev Frame.T := subgroupLie r.F.T.τ.range
abbrev Frame.V := r.ι.tangent.range
abbrev Frame.D := toralDefect r.F r.n
abbrev Frame.D₀ := defect r.F r.n r.ι
abbrev Frame.L := r.I → K
abbrev Frame.root (i : r.I) := r.p.root i.val (r.hc.sub i.property)
abbrev Frame.low (i : r.I) := r.p.vectors i.val
abbrev Frame.high (i : r.I) := (r.root i).plus.vector
abbrev Frame.axis (i : r.I) := (r.root i).corootTangent
abbrev Frame.y := cascadeSumVec r.p r.C
abbrev Frame.signed := r.rank.support.signed

omit [Algebra.FiniteType K B] in
theorem Frame.hy : G.rsq r.y = 0 := cascadeSumVec_rsq_zero r.spaces r.nd r.hc

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem Frame.y_eq : r.y = ∑ i, r.low i := by
  rw [y,cascadeSumVec,← Finset.sum_attach r.C]
  rfl

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem Frame.low_eq (i : r.I) : r.low i = (r.root i).minus.vector :=
  r.p.vectors_eq (r.hc.sub i.property)

omit [Algebra.FiniteType K B] in
theorem Frame.axis_eq (i : r.I) : G.model.ad (r.low i) (r.high i) = r.axis i := by
  rw [r.low_eq]
  exact (r.root i).coroot_bracket (r.hc.sub i.property)

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem Frame.D_le : r.D ≤ r.V := defect_le r.hn r.hi r.embed

theorem Frame.anti_zero {x : G.lie} (hx : x ∈ r.V) (ht : x ∈ r.T)
    (a : r.F.P) (ha : r.w a = -a) : r.F.T.dChar a x = 0 := by
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨D,dM,ρ,hρ,p,b⟩ := r.embed.base r.red r.redM r.d r.hn r.hi r.anti
  obtain ⟨rank,_⟩ := root_structure K M r.redM D dM
  have hu := b.placement.weight r.embed.closed (r.F.T.tangent_weight_zero ht)
  rw [map_zero] at hu
  have hv := rank.central v hu
  rw [Torus.dChar_apply,Hom.tangent_apply,← D.T.dChar_zero hv]
  symm
  apply D.T.dChar_eq hv
  intro t
  change (r.ι.point (D.T.τ t)).eval (r.F.T.charLift a) = _
  rw [b.placement t,Torus.charLift_eval, Lattice.character_pull, (p.kernel a).mpr ha]

end
end PhaseTwo.Manuscript.Long
