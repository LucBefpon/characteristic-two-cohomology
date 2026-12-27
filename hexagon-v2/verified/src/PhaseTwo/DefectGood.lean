import PhaseTwo.DefectGoodPair

/-!
# Theorem D, the good-filtration condition, and ordinary functions

Without a defect assumption, the normalization of the full involution variety
is an equivariant module summand of the untwisted Tate ring. When the cascade
coroots are independent modulo two, the same normalized model works for the
restricted nullcone and realizes the two canonical square pullbacks. These
models are strongly F-regular and have rational good filtrations for all flags.
-/

namespace PhaseTwo.DefectGood
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.AstraSprint.TheoremD
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {red : G.Reductive}

structure GoodModel (red : G.Reductive) (Y : G.AlgebraAction C) : Prop where
  split : Nonempty (SplitAlgebra (G.tateUntwist red.smooth) Y)
  strong : StronglyFRegular C
  good : ∀ (F : G.Flag) (d : F.Data), ∃ J : d.GoodFiltration Y,
    J.Rational (G.separating_of_smooth red.smooth)

theorem good_model [Algebra.FiniteType K B] {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {i : B →ₐ[K] C} (hi : Normalizes X Y i)
    (r : SplitAlgebra (G.tateUntwist red.smooth) Y) : GoodModel red Y := by
  let := hi.target
  let : Algebra.FiniteType K C := by
    rw [← RingHom.finiteType_algebraMap,← i.comp_algebraMap]
    exact hi.finite.finiteType.comp (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact ⟨⟨r⟩,tate_summand_strong red r,fun _ d => tate_summand_good red r d⟩

theorem cascade_rows (red : G.Reductive) {F : G.Flag} {d : F.Data} (rc : d.CascadeParameters)
    {p : d.RootGroups} (he : ∀ i, p.member i = rc.root i) :
    ∃ (hn : p.n ^ 2 = 1) (hx : G.rsq rc.X = 0), d.OrbitOnExt red p.n hn rc.X hx ∧
      d.OrbitRanks red.smooth p.n hn rc.X hx := by
  rw [(rc.realizes he).1]
  obtain ⟨hn,hx,o,r,_⟩ := (d.degrees red).both rc (rc.negative red)
  exact ⟨hn,hx,o,r⟩

/-- Good filtration and an equivariant module splitting for the actual
normalization of the full involution locus, in all types. -/
theorem involution_normalization (red : G.Reductive) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (Y : G.AlgebraAction R)
      (i : G.Involutions →ₐ[K] R),
      Normalizes (G.involutionAction red.smooth) Y i ∧ GoodModel red Y := by
  let := red.domain
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨hrank,hnod⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p,hs,he⟩ := rc.extend red
  obtain ⟨hn,_,o,_⟩ := cascade_rows red rc he
  have H := model_normalizes red o.group
  let X := G.involutionAction red.smooth
  let y := involutionEval p.n hn
  refine ⟨model X y,inferInstance,inferInstance,modelAction X y red.smooth,
    inclusion X y red.smooth,H,good_model H ?_⟩
  exact involutionSplit red o.group.bounds hs hnod hrank (hs.lattice hrank.central)
    (hs.longestRepresentative hrank.central).involutive (hs.longest hrank.central)

/-- The square identities specify E on all points of the two loci. -/
structure Common (red : G.Reductive) (Y : G.AlgebraAction C)
    (i : G.Cone →ₐ[K] C) (j : G.Involutions →ₐ[K] C) : Prop where
  cone : Normalizes (G.coneAction red.smooth) Y i
  involution : Normalizes (G.involutionAction red.smooth) Y j
  exp : ∀ b : G.Involutions, i (frobExpRingHom red b) = j b ^ 2
  psi : ∀ a : G.Cone, j (frobPsiRingHom red a) = i a ^ 2

/-- Under the lattice condition the canonical bijection induces an
equivariant isomorphism between the two normalizations. -/
theorem common_normalization (red : G.Reductive) (hi : CascadeCorootsMod2Indep red) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (Y : G.AlgebraAction R)
      (i : G.Cone →ₐ[K] R) (j : G.Involutions →ₐ[K] R), Common red Y i j ∧ GoodModel red Y := by
  let := red.domain
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨hrank,hnod⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p,hs,he⟩ := rc.extend red
  obtain ⟨hn,hx,o,r⟩ := cascade_rows red rc he
  obtain ⟨u,hu,hm⟩ := cascade_matches red hi hs hnod hrank rc he o r
  have hN := model_normalizes red o.lie
  have hI := normalizes_post (model_normalizes red o.group) (hm.rational red.smooth)
  let P := involutionSplit red o.group.bounds hs hnod hrank (hs.lattice hrank.central)
    (hs.longestRepresentative hrank.central).involutive (hs.longest hrank.central)
  let X := G.coneAction red.smooth
  let y := coneEval rc.X hx
  let j := hm.equiv.toAlgHom.comp
    (inclusion (G.involutionAction red.smooth) (involutionEval p.n hn) red.smooth)
  refine ⟨model X y,inferInstance,inferInstance,modelAction X y red.smooth,
    inclusion X y red.smooth,j,⟨hN,hI,?_,?_⟩,
    good_model hN (P.transport (hm.rational red.smooth))⟩
  · exact fun b => Subtype.ext (matched_exp_pullback red hu hn b)
  · exact fun a => Subtype.ext (matched_psi_pullback red hu hn a)

/-- The normalization itself witnesses the good-filtration condition. -/
theorem cone_good_of_indep (red : G.Reductive) (hi : CascadeCorootsMod2Indep red) :
    ConeOrNormHasGoodFiltration red := by
  obtain ⟨R,_,_,Y,i,_,H,hg⟩ := common_normalization red hi
  exact ⟨R,inferInstance,H.cone.target,inferInstance,Y,i,H.cone.injective,H.cone.equivariant,
    H.cone.birational,H.cone.integral,fun F d => ⟨(hg.good F d).choose⟩⟩

theorem cone_good_iff_indep (red : G.Reductive) :
    ConeOrNormHasGoodFiltration red ↔ CascadeCorootsMod2Indep red :=
  ⟨coneOrNormGoodFilt_implies_cascadeCorootsMod2Indep red,cone_good_of_indep red⟩

end
end PhaseTwo.DefectGood
