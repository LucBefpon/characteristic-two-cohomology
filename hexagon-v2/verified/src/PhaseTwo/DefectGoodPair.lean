import PhaseTwo.DefectGoodTransport

/-!
# The canonical correspondence on the two normalizations

At a matched dense pair the fixed-kernel test yields an inclusion of
infinitesimal stabilizers. The orbit ranks force equality. The resulting
isomorphism of normalizations realizes the square pullbacks in both
directions, hence agrees with E on all geometric points.
-/

namespace PhaseTwo.DefectGood
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.Extension.FixedVector CharTwo.Extension.FixedVectorOrbit
open CharTwo.AstraSprint.TheoremD
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {red : G.Reductive}
    {n u : G.Point K} {hn : n ^ 2 = 1} {x : {v : G.lie // G.rsq v = 0}}

abbrev PairMatches (red : G.Reductive) (hn : n ^ 2 = 1)
    (x : {v : G.lie // G.rsq v = 0}) (u : G.Point K) :=
  Matches u ((G.involutionAction red.smooth).stabilizer (involutionEval n hn))
    ((G.involutionAction red.smooth).orbitDifferential (involutionEval n hn)).ker
    ((G.coneAction red.smooth).stabilizer (coneEval x.1 x.2))
    ((G.coneAction red.smooth).orbitDifferential (coneEval x.1 x.2)).ker

theorem pair_matches (h : FixesKernelAt red x) (hu : u * n * u⁻¹ = (expPoint red x).1)
    (r : d.OrbitRanks red.smooth n hn x.1 x.2) : PairMatches red hn x u := by
  let := G.finite_lie
  constructor
  · intro g
    rw [mem_cone_stabilizer_iff,mem_involution_stabilizer_iff,← stabilizer_expPoint_eq red x,← hu]
    constructor
    · intro hg
      calc _ = u⁻¹ * (g * (u * n * u⁻¹) * g⁻¹) * u := by group
           _ = n := by rw [hg]; group
    · intro hg
      calc _ = u * ((u⁻¹ * g * u) * n * (u⁻¹ * g * u)⁻¹) * u⁻¹ := by group
           _ = _ := by rw [hg]
  let I := (G.involutionAction red.smooth).orbitDifferential (involutionEval n hn)
  let N := (G.coneAction red.smooth).orbitDifferential (coneEval x.1 x.2)
  have hle : N.ker.map (localAd u⁻¹) ≤ I.ker := by
    rintro _ ⟨v,hv,rfl⟩
    apply (involution_kernel red.smooth hn _).mpr
    change v ∈ ((G.coneAction red.smooth).orbitDifferential (coneEval x.1 x.2)).ker at hv
    rw [coneDifferential_ker,LinearMap.mem_ker] at hv
    have he := h v hv
    rw [← hu,localAd_mul,localAd_mul] at he
    apply (localAdEquiv u).injective
    change localAd u (localAd n (localAd u⁻¹ v)) = localAd u (localAd u⁻¹ v)
    rw [he,← localAd_mul,mul_inv_cancel,localAd_one]
  have heq : N.ker.map (localAd u⁻¹) = I.ker := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have hr : Module.finrank K I.range = Module.finrank K N.range := r.group.rank.trans r.lie.rank.symm
    have hf : Module.finrank K N.ker = Module.finrank K I.ker := by
      have hI := I.finrank_range_add_finrank_ker
      have hN := N.finrank_range_add_finrank_ker
      rw [hr] at hI
      exact Nat.add_left_cancel (hN.trans hI.symm)
    exact (LinearEquiv.finrank_map_eq (localAdEquiv u⁻¹) N.ker).trans hf
  intro v
  change v ∈ N.ker ↔ localAd u⁻¹ v ∈ I.ker
  rw [← heq]
  constructor
  · exact fun hv => ⟨v,hv,rfl⟩
  rintro ⟨w,hw,he⟩
  exact (show w = v from (localAdEquiv u⁻¹).injective he) ▸ hw

theorem matched_exp_pullback (red : G.Reductive)
    (hu : u * n * u⁻¹ = (expPoint red x).1) (hn : n ^ 2 = 1) (b : G.Involutions) :
    (G.coneAction red.smooth).orbitAt (coneEval x.1 x.2) (frobExpRingHom red b) =
      (G.regularR u ((G.involutionAction red.smooth).orbitAt (involutionEval n hn) b))^2 := by
  have he := involutionEval_translate red.smooth hn (expPoint red x).2 u hu
  change _ = (G.rightPull u _)^2
  rw [← orbitAt_translate he]
  apply G.separating_of_smooth red.smooth
  intro g
  let z : {v : G.lie // G.rsq v = 0} := ⟨localAd g x.1,by rw [localAd_sq,x.2,map_zero]⟩
  have hz : localAd g x.1 = z.1 := rfl
  have hz' : g * (expPoint red x).1 * g⁻¹ = (expPoint red z).1 :=
    (expPoint_equivariant red g x).symm
  have hc := frobExpRingHom_eval red z b
  rw [coneEval_translate red.smooth x.1 x.2 g z.2 hz,
    involutionEval_translate red.smooth (expPoint red x).2 (expPoint red z).2 g hz',
    AlgHom.comp_apply,AlgHom.comp_apply] at hc
  rw [orbitAt_eval,map_pow,orbitAt_eval]
  exact hc

theorem matched_psi_pullback (red : G.Reductive)
    (hu : u * n * u⁻¹ = (expPoint red x).1) (hn : n ^ 2 = 1) (b : G.Cone) :
    G.regularR u ((G.involutionAction red.smooth).orbitAt (involutionEval n hn)
      (frobPsiRingHom red b)) =
      ((G.coneAction red.smooth).orbitAt (coneEval x.1 x.2) b)^2 := by
  let := red.domain
  let := G.coordinate_char
  apply frobenius_inj A 2
  rw [frobenius_def,frobenius_def,← matched_exp_pullback red hu hn,
    frobExpRingHom_comp_frobPsiRingHom,map_pow,← pow_mul]

variable {p : d.RootGroups}

theorem cascade_matches (red : G.Reductive) (hi : CascadeCorootsMod2Indep red)
    (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    (rc : d.CascadeParameters) (he : ∀ i, p.member i = rc.root i)
    {hn : p.n ^ 2 = 1} {hx : G.rsq rc.X = 0}
    (o : d.OrbitOnExt red p.n hn rc.X hx)
    (r : d.OrbitRanks red.smooth p.n hn rc.X hx) :
    ∃ u : G.Point K, u * p.n * u⁻¹ = (expPoint red ⟨rc.X,hx⟩).1 ∧
      PairMatches red hn ⟨rc.X,hx⟩ u := by
  let := red.domain
  have hex := hs.lattice hrank.central
  have hw := (hs.longestRepresentative hrank.central).involutive
  have hp := hs.support.signed.positive
  have himp := hs.longest hrank.central
  let fr := buildNCompatFrame p hs hnod hrank himp
  obtain ⟨u,hu,_⟩ := exists_z_conjugation fr red hs hnod hrank hex hp hw
  have hx' : (⟨rc.X,hx⟩ : {v : G.lie // G.rsq v = 0}) =
      ⟨(p.curve (hs.support.strong p)).tangent,(p.curve _).tangent_rsq⟩ :=
    Subtype.ext ((rc.realizes he).2.2 _).symm
  have hy : u * p.n * u⁻¹ = (expPoint red ⟨rc.X,hx⟩).1 := by
    rw [hx']
    exact hu.trans (expPoint_X_eq_yStar fr red rc hs he hnod hrank hex hp hw himp
      (hs.conjugates hrank.central)).symm
  have hd : DenseConeOrbit red ⟨rc.X,hx⟩ := dense_of_row o.lie
  exact ⟨u,hy,pair_matches ((single_point_iff red hd).mpr hi) hy r⟩

end
end PhaseTwo.DefectGood
