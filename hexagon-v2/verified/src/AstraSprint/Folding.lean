import AstraSprint.FoldingLaws
import Extension.Splitting

/-!
# The corrected cascade morphism in Hexagon v1, Proposition 6.1

The source proof uses a frame normalized by the longest representative.
We compare its correction terms to the prescribed root parameters. Only
the parameters used in the correction need the standard lift convention.
The resulting morphism has the specified polynomial pullback. We retain
the reduction of the two stabilizer schemes throughout the comparison.
-/
namespace CharTwo.AstraSprint
open CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.RootWeights CharTwo.Extension.Rigidity
open CharTwo.Extension.FixedVector CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.Splitting
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- Only the parameters on the opposite pairs of correction roots enter
this condition. The product n of the standard lifts is an involution. -/
def CorrectionNormalized (p : d.RootGroups) : Prop :=
  ∀ (a : F.P) (ha : a ∈ d.roots), -a ∈ weightNeg4 d →
    Root.NCompatible p.n (p.root a ha)

/-- The standard lift of w₀ interchanges the two signed parameters on R. -/
def StandardOnR (p : d.RootGroups) : Prop :=
  ∀ (a : F.P) (ha : a ∈ d.roots), d.w₀ a = -a →
    Root.NCompatible p.n (p.root a ha)

theorem StandardOnR.normalized {p : d.RootGroups} (h : StandardOnR p) :
    CorrectionNormalized p := by
  intro a ha hm
  apply h a ha
  have hneg := ((mem_negatedRoots d).mp (Finset.mem_filter.mp hm).1).2
  rwa [map_neg, neg_inj] at hneg

/-- The n and X of (2.3) use the prescribed cascade choices. -/
def cascadeOf (p : d.RootGroups) : d.CascadeParameters := ⟨p.member⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem standard_frame (p : d.RootGroups) (fr : NCompatFrame p)
    (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    (hex : d.Expansion) (hw : d.InvolutiveLongest) :
    StandardOnR (fr.toRootGroups hs hnod hrank) := by
  intro a ha ha'
  have hm := mem_posNegatedRoots.mpr ⟨ha, ha'⟩
  rw [fr.toRootGroups_n hs hnod hrank hex hw]
  change Root.NCompatible p.n
    (if h : a ∈ posNegatedRoots d then fr.root a h else p.root a ha)
  rw [dite_eq_left hm]
  exact fr.compat a hm

/-- For fixed cascade data, any two normalized extensions yield exactly
the same corrected curve, including all its higher coefficients. -/
theorem correctedPath_unique (red : G.Reductive)
    {p q : d.RootGroups} (hp : CorrectionNormalized p) (hq : CorrectionNormalized q)
    (hc : ∀ i, p.member i = q.member i) (hex : d.Expansion) (ht : d.PositiveHeights) :
    correctedPath hex ht p = correctedPath hex ht q := by
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  have hn : p.n = q.n := by simp only [RootGroups.n, RootGroups.nList, hc]
  apply Point.polynomial_ext
  intro t
  rw [correctedPath_at, correctedPath_at, correctedPoint, correctedPoint]
  have hl : p.lowerProduct t = q.lowerProduct t := by simp only [RootGroups.lowerProduct, hc]
  rw [hl]
  apply congrArg (q.lowerProduct t * ·)
  unfold correctionProduct
  apply congrArg List.prod
  apply List.map_congr_left
  intro a _
  have ha := weightNeg4_neg_mem_roots d hex ht a.property
  have hm : - -a.val ∈ weightNeg4 d := by rw [neg_neg]; exact a.property
  have hp' := hp _ ha hm
  rw [hn] at hp'
  exact (Root.n_compatible_unique hrank.support hnod hrank ha (hq _ ha hm) hp').2.1 _

/-- A normalized extension exists for every choice on the cascade. -/
theorem exists_standard_extension (red : G.Reductive) (r : d.CascadeParameters) :
    ∃ p : d.RootGroups, (∀ i, p.member i = r.root i) ∧ StandardOnR p := by
  let := red.domain
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  obtain ⟨p, hs, he⟩ := r.extend red
  have hex := hs.lattice hrank.central
  have hw := (hs.longestRepresentative hrank.central).involutive
  let fr := buildNCompatFrame p hs hnod hrank (hs.longest hrank.central)
  refine ⟨fr.toRootGroups hs hnod hrank, ?_, standard_frame p fr hs hnod hrank hex hw⟩
  intro i
  exact (fr.toRootGroups_member hs hnod hrank hex hw i).trans (he i)

/-- The two J's are compared by their defining radical ideals. -/
theorem reduced_stabilizers (red : G.Reductive) {y y' : G.Point K} {x x' : G.lie}
    {hy : y^2 = 1} {hx : G.rsq x = 0} {hy' : y'^2 = 1} {hx' : G.rsq x' = 0}
    (he : y = y') (hf : x = x')
    (hs : (G.involutionAction red.smooth).stabilizer (involutionEval y hy) =
      (G.coneAction red.smooth).stabilizer (coneEval x hx)) :
    ((G.involutionAction red.smooth).schemeStabilizer (involutionEval y' hy')).ideal.radical =
      ((G.coneAction red.smooth).schemeStabilizer (coneEval x' hx')).ideal.radical := by
  subst y'
  subst x'
  rw [AlgebraAction.stabilizer_radical, AlgebraAction.stabilizer_radical, hs]

/-- Proposition 6.1 for the specified root family. The pullback is the
product in (6.1), including substitution of the square in every correction
factor. The two scaling identities use the conventions of (2.4). -/
structure CorrectedAt (red : G.Reductive) (p : d.RootGroups)
    (hex : d.Expansion) (ht : d.PositiveHeights) (φ : (additiveLine K).Hom G) : Prop where
  formula : φ.pull = (correctedPath hex ht p).eval
  ground : ∀ t : K, φ.point (linePoint K t) = correctedPoint hex ht p t
  velocity : φ.tangent (lineArc K).tangent = (cascadeOf p).X
  dilates : ∀ (R : Type) [CommRing R] [Algebra K R] (s : Rˣ) (t : R),
    (d.etaAt s)⁻¹ * φ.point (linePoint K t) * d.etaAt s = φ.point (linePoint K ((s : R)^2 * t))
  scales : ∀ (R : Type) [CommRing R] [Algebra K R] (s : Rˣ),
    G.adj (d.etaAt s) (G.scalarLie R (cascadeOf p).X) = (s : R)^2 • G.scalarLie R (cascadeOf p).X
  conjugate : ∃ g : G.Point K, g * (cascadeOf p).n * g⁻¹ = yStar hex ht p
  square : (yStar hex ht p)^2 = 1
  restricted : G.rsq (cascadeOf p).X = 0
  reduced :
    ((G.involutionAction red.smooth).schemeStabilizer
      (involutionEval (yStar hex ht p) square)).ideal.radical =
    ((G.coneAction red.smooth).schemeStabilizer
      (coneEval (cascadeOf p).X restricted)).ideal.radical

/-- Hexagon v1, Proposition 6.1. Only the correction parameters must
use the normalization under n. The weight hypotheses and the comparison
between that normalization and the canonical frame are derived here. -/
theorem proposition_6_1 (red : G.Reductive) (p : d.RootGroups)
    (hc : CorrectionNormalized p) :
    ∃ (hex : d.Expansion) (ht : d.PositiveHeights) (φ : (additiveLine K).Hom G),
      CorrectedAt red p hex ht φ := by
  let := red.domain
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  have hs : p.RootSpaces := hrank.rootSpaces p.root hnod
  have hex := hs.lattice hrank.central
  have ht := hs.support.signed.positive
  have hw := (hs.longestRepresentative hrank.central).involutive
  have himp := hs.longest hrank.central
  have hopp := hs.conjugates hrank.central
  let strong := hs.support.strong p
  let fr := buildNCompatFrame p hs hnod hrank himp
  let p' := fr.toRootGroups hs hnod hrank
  have hc' : CorrectionNormalized p' := (standard_frame p fr hs hnod hrank hex hw).normalized
  have heq := correctedPath_unique red hc' hc (fr.toRootGroups_member hs hnod hrank hex hw) hex ht
  have hy : yStar hex ht p' = yStar hex ht p := by
    unfold yStar
    rw [← correctedPath_at, ← correctedPath_at, heq]
  let r := cascadeOf p
  have he : ∀ i, p.member i = r.root i := fun _ => rfl
  obtain ⟨hn, _, hx⟩ := r.realizes he
  have hX : (p.curve strong).tangent = r.X := hx strong
  have hsq : (yStar hex ht p)^2 = 1 := by
    rw [← hy]
    exact yStar_sq_one fr hs hnod hrank hex ht hw
  have hrsq : G.rsq r.X = 0 := by rw [← hX]; exact (p.curve strong).tangent_rsq
  have hadd (s t : K) :
      Point.specializeAt (s+t) (correctedPath hex ht p) =
      Point.specializeAt s (correctedPath hex ht p) * Point.specializeAt t (correctedPath hex ht p) := by
    rw [correctedPath_at, correctedPath_at, correctedPath_at]
    exact correctedPoint_add hex hs.support ht hw p strong s t
  let φ := pathHom (correctedPath hex ht p) hadd
  have ground (t : K) : φ.point (linePoint K t) = correctedPoint hex ht p t :=
    (pathHom_ground _ hadd t).trans (correctedPath_at hex ht p t)
  refine ⟨hex, ht, φ, rfl, ground, ?_, ?_, ?_, ?_, hsq, hrsq, ?_⟩
  · refine Eq.trans ?_ ((correctedArc_tangent hex hs.support ht hw p strong).trans hX)
    apply Subtype.ext
    apply Dual.ext
    intro a
    rw [Hom.tangent_apply, lineArc_unit, Arc.tangent_apply]
    rfl
  · intro R _ _ s t
    apply line_dilates φ _ s t
    intro u a
    rw [ground, ground]
    exact correctedPoint_dilates hex ht hw p strong u a
  · intro R _ _ s
    exact eta_velocity r.X (r.formulas red).scale s
  · obtain ⟨g, hg, _⟩ := exists_z_conjugation fr red hs hnod hrank hex ht hw
    refine ⟨g, ?_⟩
    rw [← hn]
    exact hg.trans hy
  · have hstab := stabilizer_yStar_eq_stabilizer_X fr red r hs he hnod hrank hex ht hw himp hopp
    exact reduced_stabilizers red hy hX hstab

/-- A presentation-independent formulation for any prescribed cascade.
The normalized extension, and the witnesses used to define the product,
are existentially quantified. -/
def Corrects (red : G.Reductive) (r : d.CascadeParameters) (φ : (additiveLine K).Hom G) : Prop :=
  ∃ (p : d.RootGroups) (hex : d.Expansion) (ht : d.PositiveHeights),
    (∀ i, p.member i = r.root i) ∧ StandardOnR p ∧ CorrectedAt red p hex ht φ

/-- Every cascade family admits exactly one morphism so presented. This
does not assert uniqueness of arbitrary additive curves of velocity X. -/
theorem unique_correction (red : G.Reductive) (r : d.CascadeParameters) :
    ∃! φ : (additiveLine K).Hom G, Corrects red r φ := by
  obtain ⟨p, he, hp⟩ := exists_standard_extension red r
  obtain ⟨hex, ht, φ, H⟩ := proposition_6_1 red p hp.normalized
  refine ⟨φ, ⟨p, hex, ht, he, hp, H⟩, ?_⟩
  rintro ψ ⟨q, hex', ht', hf, hq, H'⟩
  apply Hom.ext
  rw [H'.formula, H.formula]
  exact congrArg Point.eval (correctedPath_unique red hq.normalized hp.normalized
    (fun i => (hf i).trans (he i).symm) hex' ht')

end
end CharTwo.AstraSprint

#print axioms CharTwo.AstraSprint.correctedPath_unique
#print axioms CharTwo.AstraSprint.exists_standard_extension
#print axioms CharTwo.AstraSprint.reduced_stabilizers
#print axioms CharTwo.AstraSprint.proposition_6_1
#print axioms CharTwo.AstraSprint.unique_correction
