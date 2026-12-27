import AstraSprint.Folding

/-!
# The sign convention before Proposition 6.1

In characteristic two Chevalley lifts permute the parameters without
signs. On the subsystem R this convention is equivalent to the single
normalization by the product n of the cascade lifts. The forward direction
only uses the individual reflections in the cascade.
-/
namespace CharTwo.AstraSprint
open CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.RootWeights CharTwo.Extension.Rigidity
open CharTwo.Extension.FixedVector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- The two parameters supplied with each positive root, indexed by
signed roots. Off the root system this is set to the identity. -/
def signedParam (p : d.RootGroups) (a : F.P) (t : K) : G.Point K :=
  if ha : a ∈ d.roots then (p.root a ha).plus.u t
  else if ha : -a ∈ d.roots then (p.root (-a) ha).minus.u t
  else 1

theorem signedParam_pos (p : d.RootGroups) {a : F.P} (ha : a ∈ d.roots) (t : K) :
    signedParam p a t = (p.root a ha).plus.u t :=
  dite_eq_left ha

theorem signedParam_neg (p : d.RootGroups) (hs : d.RootSupport) {a : F.P}
    (ha : a ∈ d.roots) (t : K) :
    signedParam p (-a) t = (p.root a ha).minus.u t := by
  have hpos : - -a ∈ d.roots := by rwa [neg_neg]
  have cong {b : F.P} (hb : b ∈ d.roots) (he : b = a) :
      (p.root b hb).minus.u t = (p.root a ha).minus.u t := by subst b; rfl
  rw [signedParam, dite_eq_right (hs.signed.asymmetric ha), dite_eq_left hpos]
  exact cong hpos (neg_neg a)

/-- The sign-free reflection formula of the manuscript restricted to R.
Each conjugating element is one rank-one lift. -/
def LiftRule (p : d.RootGroups) : Prop :=
  ∀ (a : F.P) (ha : a ∈ d.roots), d.w₀ a = -a →
  ∀ (b : F.P), b ∈ negatedRoots d → ∀ t : K,
    (p.root a ha).n * signedParam p b t * (p.root a ha).n⁻¹ =
      signedParam p (d.rootReflection a b) t

variable [CharP K 2] [IsAlgClosed K]

theorem LiftRule.product {p : d.RootGroups} (h : LiftRule p) (hs : p.RootSpaces)
    (hex : d.Expansion) (hw : d.InvolutiveLongest) (l : List d.cascade)
    {b : F.P} (hb : b ∈ negatedRoots d) (t : K) :
    d.actionList l b ∈ negatedRoots d ∧
    p.nList l * signedParam p b t * (p.nList l)⁻¹ = signedParam p (d.actionList l b) t := by
  induction l with
  | nil =>
    change b ∈ negatedRoots d ∧ (1 : G.Point K) * _ * 1⁻¹ = signedParam p b t
    rw [one_mul, inv_one, mul_one]
    exact ⟨hb, rfl⟩
  | cons i l ih =>
    have hi := mem_posNegatedRoots.mp (cascade_mem_posNegatedRoots hex hw i.property)
    refine ⟨rootReflection_mem_negatedRoots p hs hi.1 hi.2 ih.1, ?_⟩
    let n := (p.member i).n
    change n * p.nList l * signedParam p b t * (n * p.nList l)⁻¹ =
      signedParam p (d.rootReflection i.val (d.actionList l b)) t
    rw [mul_inv_rev]
    calc
      _ = n * (p.nList l * signedParam p b t * (p.nList l)⁻¹) * n⁻¹ := by
        simp only [mul_assoc]
      _ = _ := by rw [ih.2]; exact h i.val hi.1 hi.2 _ ih.1 t

variable [Algebra.FiniteType K A]

theorem LiftRule.standard {p : d.RootGroups} (h : LiftRule p) (red : G.Reductive) :
    StandardOnR p := by
  let := red.domain
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  have hs : p.RootSpaces := hrank.rootSpaces p.root hnod
  have hex := hs.lattice hrank.central
  have hw := (hs.longestRepresentative hrank.central).involutive
  intro a ha haw t
  have hm := posNegatedRoots_subset_negatedRoots (mem_posNegatedRoots.mpr ⟨ha, haw⟩)
  have H := (h.product hs hex hw d.order hm t).2
  have he : d.actionList d.order a = -a := by
    change d.cascadeAction a = _
    rw [d.expansion_iff.mp hex]
    exact haw
  rw [he, signedParam_pos p ha, signedParam_neg p hs.support ha] at H
  change p.n * _ * p.n⁻¹ = _ at H
  rw [(hs.support.strong p).n_inv] at H
  exact H

/-- The converse uses the canonical-frame root-string theorem from
the earlier development. This also supplies examples of the lift rule
for every choice of parameters on the cascade. -/
theorem StandardOnR.lifts {p : d.RootGroups} (h : StandardOnR p) (red : G.Reductive) :
    LiftRule p := by
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  have hs : p.RootSpaces := hrank.rootSpaces p.root hnod
  let fr : NCompatFrame p :=
    { root := fun a ha => p.root a (mem_posNegatedRoots.mp ha).1
      compat := fun a ha => h a (mem_posNegatedRoots.mp ha).1 (mem_posNegatedRoots.mp ha).2
      cascade_eq := fun _ _ => rfl }
  have hp (a : F.P) (ha : a ∈ negatedRoots d) (t : K) :
      (fr.param a ha).u t = signedParam p a t := by
    obtain ⟨has, haw⟩ := (mem_negatedRoots d).mp ha
    rcases (d.mem_signedRoots a).mp has with hpos | hneg
    · rw [fr.param_pos ha (mem_posNegatedRoots.mpr ⟨hpos, haw⟩), signedParam_pos p hpos]
    · have hm : -a ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hneg, by rw [map_neg, haw]⟩
      have hnp : a ∉ d.roots := fun ha' => hs.support.signed.asymmetric ha' hneg
      rw [fr.param_neg_u hs.support ha hm, signedParam, dite_eq_right hnp, dite_eq_left hneg]
  intro a ha haw b hb t
  have hpos := mem_posNegatedRoots.mpr ⟨ha, haw⟩
  have H := fr.rootN_conj_param hs hnod hrank hpos hb t
  rw [hp, hp] at H
  rw [inv_eq_of_mul_eq_one_right (Root.n_sq (p.root a ha))]
  exact H

theorem liftRule_iff (red : G.Reductive) (p : d.RootGroups) :
    LiftRule p ↔ StandardOnR p :=
  ⟨fun h => h.standard red, fun h => h.lifts red⟩

/-- Reconstruct the two unipotent generation properties from the
given rank-one maps, so the statement needs no generation hypotheses. -/
def familyOf (red : G.Reductive) (r : ∀ a ∈ d.roots, d.Root a) : d.RootGroups :=
  (root_structure K G red F d).1.parameters r (root_structure K G red F d).2

theorem familyOf_root (red : G.Reductive) (r : ∀ a ∈ d.roots, d.Root a)
    (a : F.P) (ha : a ∈ d.roots) : (familyOf red r).root a ha = r a ha := rfl

/-- V1 Proposition 6.1 for a prescribed Chevalley family, using only
the individual lift rule on R from the convention preceding (2.1). -/
theorem proposition_6_1_of_lifts (red : G.Reductive) (r : ∀ a ∈ d.roots, d.Root a)
    (h : LiftRule (familyOf red r)) :
    ∃ (hex : d.Expansion) (ht : d.PositiveHeights) (φ : (additiveLine K).Hom G),
      CorrectedAt red (familyOf red r) hex ht φ :=
  proposition_6_1 red _ (h.standard red).normalized

/-- No extension or lift rule is assumed for an arbitrary cascade. -/
theorem exists_lifts (red : G.Reductive) (r : d.CascadeParameters) :
    ∃ p : d.RootGroups, (∀ i, p.member i = r.root i) ∧ LiftRule p := by
  obtain ⟨p, he, hp⟩ := exists_standard_extension red r
  exact ⟨p, he, hp.lifts red⟩

end
end CharTwo.AstraSprint

#print axioms CharTwo.AstraSprint.liftRule_iff
#print axioms CharTwo.AstraSprint.proposition_6_1_of_lifts
#print axioms CharTwo.AstraSprint.exists_lifts
